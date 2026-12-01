# Independent textbook Bellman backward-induction DP oracle for finite-horizon MDPs:
#   V_H(s) = max_a [R[s, a] + R_term[s]]
#   V_t(s) = max_a [R[s, a] + gamma * sum_{s'} trans[s, a, s'] * V_{t+1}(s')]
#   V* = sum_s p0[s] * V_1(s)
function _bellman_dp(p0::Vector{Float64}, trans::Array{Float64,3}, R::Matrix{Float64},
                     gamma::Float64, H::Int; R_term::Vector{Float64}=zeros(length(p0)))
    ns, na = size(R)
    V = zeros(Float64, ns, H)
    pol = zeros(Int, ns, H)
    for s in 1:ns
        best_v = -Inf
        best_a = 1
        for a in 1:na
            val = R[s, a] + R_term[s]
            if val > best_v
                best_v = val
                best_a = a
            end
        end
        V[s, H] = best_v
        pol[s, H] = best_a
    end
    for t in (H - 1):-1:1
        for s in 1:ns
            best_v = -Inf
            best_a = 1
            for a in 1:na
                cont = 0.0
                for sp in 1:ns
                    cont += trans[s, a, sp] * V[sp, t + 1]
                end
                val = R[s, a] + gamma * cont
                if val > best_v
                    best_v = val
                    best_a = a
                end
            end
            V[s, t] = best_v
            pol[s, t] = best_a
        end
    end
    expected_val = sum(p0[s] * V[s, 1] for s in 1:ns)
    return expected_val, pol, V
end

@testset "DynamicInfluenceDiagram" begin
    @testset "unrolling structure, no-forgetting, and discounted stage utilities" begin
        did = sequential_harvest_did(; discount=0.9, horizon=3)
        @test discount_factor(did) == 0.9
        @test horizon(did) == 3
        @test current_variables(did) == [:Stock, :Harvest]
        @test Set(lagged_variables(did)) ==
              Set([lagged(:Stock, 1), lagged(:Harvest, 1)])
        @test slice_variables(did, 2) == [:Stock_2, :Harvest_2]
        @test occursin("DynamicInfluenceDiagram", sprint(show, did))
        @test validate(did; semantics=true) === nothing

        um = unroll(did, 3)
        @test um isa InfluenceDiagramModel
        @test syntax(um) isa InfluenceDiagram
        @test validate(um; closed=true, unique_names=true, semantics=true) === nothing
        @test is_unrolled(um)
        @test horizon(um) == 3
        @test is_no_forgetting(um)

        # Time-indexed variable names and temporal transitions.
        @test Set(variable_names(syntax(um))) ==
              Set([:Stock_1, :Harvest_1, :Stock_2, :Harvest_2, :Stock_3, :Harvest_3])
        @test time_index(:Stock_2) == (:Stock, 2)
        @test variable_name.(Ref(syntax(um)), parents(syntax(um), :Stock_2)) ==
              [:Stock_1, :Harvest_1]
        @test variable_name.(Ref(syntax(um)), parents(syntax(um), :Stock_3)) ==
              [:Stock_2, :Harvest_2]
        @test decision_names(syntax(um)) == [:Harvest_1, :Harvest_2, :Harvest_3]
        @test Set(information_names(syntax(um), :Harvest_2)) ==
              Set([:Stock_1, :Harvest_1, :Stock_2])
        @test Set(information_names(syntax(um), :Harvest_3)) ==
              Set([:Stock_1, :Harvest_1, :Stock_2, :Harvest_2, :Stock_3])

        # Stage utilities discounted by gamma^(t - 1).
        base_u = [0.0 12.0; 5.0 30.0]
        @test utility(um, :Yield_1).table ≈ base_u
        @test utility(um, :Yield_2).table ≈ 0.9 .* base_u
        @test utility(um, :Yield_3).table ≈ 0.81 .* base_u
    end

    @testset "exact parity with Bellman DP backward induction (2-stage and 3-stage)" begin
        p0 = [0.4, 0.6]
        trans = zeros(2, 2, 2)
        trans[1, 1, :] = [0.35, 0.65]
        trans[1, 2, :] = [0.95, 0.05]
        trans[2, 1, :] = [0.05, 0.95]
        trans[2, 2, :] = [0.55, 0.45]
        R = [0.0 12.0; 5.0 30.0]
        actions = [:conserve, :harvest]

        for gamma in (1.0, 0.9, 0.75), H in (1, 2, 3)
            did = sequential_harvest_did(; discount=gamma, horizon=H)
            dp_val, dp_pol, _ = _bellman_dp(p0, trans, R, gamma, H)

            sol_dve = solve_dynamic(did, H)
            @test isapprox(sol_dve.expected_utility, dp_val; atol=1e-12)
            @test sol_dve.diagnostics.horizon == H
            @test sol_dve.diagnostics.discount == gamma

            # Check optimal stage-1 action matches Bellman DP for every initial state!
            p1 = sol_dve.strategy[:Harvest_1]
            @test p1(:low) == actions[dp_pol[1, 1]]
            @test p1(:high) == actions[dp_pol[2, 1]]

            # Also cross-check against ExhaustivePolicySearch for H <= 2 (H=3 has 2^32 policies).
            if H <= 2
                sol_ex = solve_dynamic(did, H; backend=ExhaustivePolicySearch())
                @test isapprox(sol_ex.expected_utility, dp_val; atol=1e-12)
            end
        end

        # Verify intertemporal conservation shift:
        # At H = 1 (myopic), harvesting in :low is optimal (12 > 0).
        # At H = 3 (gamma = 0.9), conserving in :low at stage 1 is strictly optimal!
        sol1 = solve_dynamic(sequential_harvest_did(; discount=0.9, horizon=1), 1)
        sol3 = solve_dynamic(sequential_harvest_did(; discount=0.9, horizon=3), 3)
        @test sol1.strategy[:Harvest_1](:low) == :harvest
        @test sol3.strategy[:Harvest_1](:low) == :conserve
        @test sol3.strategy[:Harvest_1](:high) == :harvest
    end

    @testset "terminal utilities and FunctionUtility discounting" begin
        p0 = [0.4, 0.6]
        trans = zeros(2, 2, 2)
        trans[1, 1, :] = [0.35, 0.65]
        trans[1, 2, :] = [0.95, 0.05]
        trans[2, 1, :] = [0.05, 0.95]
        trans[2, 2, :] = [0.55, 0.45]
        R = [0.0 12.0; 5.0 30.0]
        R_term = [0.0, 25.0]
        gamma = 0.85

        base = sequential_harvest_did(; discount=gamma, horizon=3)
        did_term = DynamicInfluenceDiagram(initial_network(base), transition_network(base);
                                           discount=gamma, horizon=3,
                                           terminal_utilities=Dict(:Salvage => (:Stock => R_term)))
        dp_val, _, _ = _bellman_dp(p0, trans, R, gamma, 3; R_term=R_term)
        sol = solve_dynamic(did_term, 3)
        @test isapprox(sol.expected_utility, dp_val; atol=1e-12)

        # FunctionUtility stage utility discounts identically to TabularUtility.
        fn_u = (s, a) -> s == :low ? (a == :conserve ? 0.0 : 12.0) :
                         (a == :conserve ? 5.0 : 30.0)
        did_fn = bind_utility(base, :Yield => fn_u; slice=:both)
        sol_fn = solve_dynamic(did_fn, 3)
        sol_tab = solve_dynamic(base, 3)
        @test isapprox(sol_fn.expected_utility, sol_tab.expected_utility; atol=1e-12)
    end

    @testset "noisy ecological monitoring (POMDP) and limited-memory unrolling" begin
        did_mdp = sequential_harvest_did(; discount=0.9, horizon=2, monitoring=false)
        did_pomdp = sequential_harvest_did(; discount=0.9, horizon=2, monitoring=true)

        sol_dve = solve_dynamic(did_pomdp, 2)
        sol_ex = solve_dynamic(did_pomdp, 2; backend=ExhaustivePolicySearch())
        @test isapprox(sol_dve.expected_utility, sol_ex.expected_utility; atol=1e-12)

        # Perfect state observability is never worse than noisy monitoring, and strictly
        # dominates at H = 3 where the optimal stage-1 action depends on the stock state.
        sol_mdp = solve_dynamic(did_mdp, 2)
        @test sol_mdp.expected_utility >= sol_dve.expected_utility - 1e-12
        sol_mdp3 = solve_dynamic(sequential_harvest_did(; discount=0.9, horizon=3,
                                                        monitoring=false), 3)
        sol_pomdp3 = solve_dynamic(sequential_harvest_did(; discount=0.9, horizon=3,
                                                          monitoring=true), 3)
        @test sol_mdp3.expected_utility > sol_pomdp3.expected_utility

        # Limited-memory unrolling (no_forgetting = false) forgets past observations and
        # achieves expected utility <= perfect-recall optimum.
        um_lm = unroll(did_pomdp, 2; no_forgetting=false)
        @test !is_no_forgetting(um_lm)
        @test_throws IrregularDiagramError optimize(um_lm, DecisionVariableElimination())
        sol_lm = solve_dynamic(did_pomdp, 2; backend=ExhaustivePolicySearch(),
                               no_forgetting=false)
        @test sol_lm.expected_utility <= sol_dve.expected_utility + 1e-12
    end

    @testset "validation and error handling" begin
        did = sequential_harvest_did(; discount=0.9, horizon=2)
        @test_throws ArgumentError DynamicInfluenceDiagram(initial_network(did),
                                                           transition_network(did);
                                                           discount=0.0)
        @test_throws ArgumentError DynamicInfluenceDiagram(initial_network(did),
                                                           transition_network(did);
                                                           discount=1.2)
        @test_throws HorizonError DynamicInfluenceDiagram(initial_network(did),
                                                          transition_network(did);
                                                          horizon=0)
        @test_throws HorizonError unroll(did, 0)
        @test_throws NotUnrolledError horizon(umbrella_model())

        # Invalid template: lagged variable with wrong states.
        ini_bad = influence_diagram(:S => [:a, :b], :A => [:x, :y]; decisions=[:A => :S],
                                    utilities=[:U => (:S, :A)])
        tr_bad = influence_diagram(:S => [:a, :b], :A => [:x, :y],
                                   lagged(:S, 1) => [:a, :c];
                                   mechanisms=[:S => lagged(:S, 1)],
                                   decisions=[:A => :S], utilities=[:U => (:S, :A)],
                                   closed=false)
        @test_throws DynamicTemplateError DynamicInfluenceDiagram(ini_bad, tr_bad)
    end
end
