"""
Dynamic influence diagrams (DIDs): 2-slice temporal decision templates that [`unroll`](@ref)
into standard [`InfluenceDiagramModel`](@ref)s over finite horizons ``t = 1, \\dots, H``
with time-indexed node names (`:State_1`, `:Action_1`, `:State_2`, ...), inter-slice
transition CPTs, preserved no-forgetting and decision-precedence arcs, and discounted
stage utilities ``\\gamma^{t-1} U_t``.
"""

"""
    DynamicInfluenceDiagram

A 2-slice dynamic influence diagram template:

- `initial::InfluenceDiagramModel`: slice ``t = 1`` diagram, initial chance CPTs, and
  stage-1 utilities;
- `transition::InfluenceDiagramModel`: slice ``t \\ge 2`` template over current variables
  `X` and lagged variables `lagged(:X, 1)` (written `X[t-1]`), carrying intra-slice edges,
  inter-slice temporal transition CPTs, decisions, information sets, and stage utilities;
- `discount::Float64`: per-stage discount factor ``\\gamma \\in (0, 1]`` (stage ``t``
  utilities are multiplied by ``\\gamma^{t-1}``);
- `horizon::Int`: default planning horizon ``H \\ge 1``;
- `no_forgetting::Bool`: when `true` (default), [`unroll`](@ref) adds all missing
  perfect-recall information arcs across and within slices so
  [`DecisionVariableElimination`](@ref) solves the unrolled diagram exactly;
- `terminal_utilities::Dict{Symbol,AbstractUtility}` and
  `terminal_scopes::Dict{Symbol,Vector{Symbol}}`: optional terminal utilities applied only
  at the final slice ``t = H`` (scaled by ``\\gamma^{H-1}``).

Compile to a finite horizon with [`unroll`](@ref) and solve directly with
[`solve_dynamic`](@ref).
"""
struct DynamicInfluenceDiagram
    initial::InfluenceDiagramModel
    transition::InfluenceDiagramModel
    discount::Float64
    horizon::Int
    no_forgetting::Bool
    terminal_utilities::Dict{Symbol,AbstractUtility}
    terminal_scopes::Dict{Symbol,Vector{Symbol}}
end

function _parse_terminal_utilities(initial::InfluenceDiagramModel,
                                   term::AbstractDict)
    us = Dict{Symbol,AbstractUtility}()
    sc = Dict{Symbol,Vector{Symbol}}()
    id = syntax(initial)
    for (k, v) in pairs(term)
        name = Symbol(k)
        if v isa AbstractUtility
            u_scope = scope(v)
            us[name] = v
            sc[name] = collect(Symbol, u_scope)
        elseif v isa Pair
            raw_scope, val = v
            svec = _name_list(raw_scope)
            axes = FiniteAxis[only(factors(space(initial, x))) for x in svec]
            u_obj = if val isa AbstractUtility
                val
            elseif val isa Function
                FunctionUtility(svec, val)
            else
                TabularUtility(axes, val)
            end
            us[name] = u_obj
            sc[name] = svec
        else
            throw(ArgumentError("terminal utility :$name must be an AbstractUtility or `scope => table_or_function` pair"))
        end
        for x in sc[name]
            has_variable(id, x) || throw(UnknownVariableError(x))
        end
    end
    return us, sc
end

"""
    DynamicInfluenceDiagram(initial::InfluenceDiagramModel, transition::InfluenceDiagramModel;
                            discount = 1.0, horizon = 2, no_forgetting = true,
                            terminal_utilities = Dict(), validate = true) -> DynamicInfluenceDiagram
    DynamicInfluenceDiagram(initial::InfluenceDiagram, transition::InfluenceDiagram; kwargs...)

Construct a [`DynamicInfluenceDiagram`](@ref) from an initial-slice diagram/model and a
2-slice transition diagram/model. Lagged parent references use `lagged(:X, 1)` (i.e.
`Symbol("X[t-1]")`). Throws `ArgumentError` if `discount` is outside `(0, 1]`,
`HorizonError` if `horizon < 1`, and `DynamicTemplateError` (when `validate = true`) if
the template is structurally inconsistent.
"""
function DynamicInfluenceDiagram(initial::InfluenceDiagramModel,
                                 transition::InfluenceDiagramModel;
                                 discount::Real=1.0,
                                 horizon::Integer=2,
                                 no_forgetting::Bool=true,
                                 terminal_utilities::AbstractDict=Dict{Symbol,Any}(),
                                 validate::Bool=true)
    g = Float64(discount)
    (isfinite(g) && 0.0 < g <= 1.0) ||
        throw(ArgumentError("discount factor must lie in (0, 1], got $discount"))
    H = Int(horizon)
    H >= 1 || throw(HorizonError(H, 1, 1))
    tu, ts = _parse_terminal_utilities(initial, terminal_utilities)
    did = DynamicInfluenceDiagram(initial, transition, g, H, no_forgetting, tu, ts)
    validate && InfluenceDiagrams.validate(did)
    return did
end

function DynamicInfluenceDiagram(initial::InfluenceDiagram,
                                 transition::InfluenceDiagram; kwargs...)
    return DynamicInfluenceDiagram(InfluenceDiagramModel(initial),
                                   InfluenceDiagramModel(transition); kwargs...)
end

initial_network(did::DynamicInfluenceDiagram) = did.initial
transition_network(did::DynamicInfluenceDiagram) = did.transition
horizon(did::DynamicInfluenceDiagram) = did.horizon

"""
    discount_factor(did::DynamicInfluenceDiagram) -> Float64

The per-stage discount factor ``\\gamma \\in (0, 1]`` of `did`.
"""
discount_factor(did::DynamicInfluenceDiagram) = did.discount

function current_variables(did::DynamicInfluenceDiagram)
    return filter(x -> !is_lagged(x), variable_names(syntax(did.transition)))
end

function lagged_variables(did::DynamicInfluenceDiagram)
    return filter(is_lagged, variable_names(syntax(did.transition)))
end

function slice_variables(did::DynamicInfluenceDiagram, t::Integer)
    t >= 1 || throw(ArgumentError("slice index must be at least 1, got $t"))
    return Symbol[variable_at(x, t) for x in current_variables(did)]
end

function is_unrolled(m::InfluenceDiagramModel)
    r = get(extras(m), UNROLLED_EXTRA, nothing)
    return r isa AbstractDict && haskey(r, :horizon)
end

function horizon(m::InfluenceDiagramModel)
    is_unrolled(m) || throw(NotUnrolledError(:horizon))
    return Int(extras(m)[UNROLLED_EXTRA][:horizon])
end

function Base.:(==)(a::DynamicInfluenceDiagram, b::DynamicInfluenceDiagram)
    return a.initial == b.initial && a.transition == b.transition &&
           a.discount == b.discount && a.horizon == b.horizon &&
           a.no_forgetting == b.no_forgetting &&
           a.terminal_utilities == b.terminal_utilities &&
           a.terminal_scopes == b.terminal_scopes
end

function Base.hash(d::DynamicInfluenceDiagram, h::UInt)
    return hash(d.terminal_scopes,
                hash(d.terminal_utilities,
                     hash(d.no_forgetting,
                          hash(d.horizon,
                               hash(d.discount,
                                    hash(d.transition, hash(d.initial, h)))))))
end

function Base.show(io::IO, did::DynamicInfluenceDiagram)
    return print(io, "DynamicInfluenceDiagram(", length(current_variables(did)),
                 " variables/slice, ", nparts(syntax(did.transition), :Decision),
                 " decision", nparts(syntax(did.transition), :Decision) == 1 ? "" : "s",
                 "/slice, discount = ", did.discount, ", horizon = ", did.horizon, ")")
end

# Semantic binding helpers on a DynamicInfluenceDiagram
#######################################################

function _with_did_slices(did::DynamicInfluenceDiagram, ini::InfluenceDiagramModel,
                          tr::InfluenceDiagramModel)
    return DynamicInfluenceDiagram(ini, tr, did.discount, did.horizon, did.no_forgetting,
                                   copy(did.terminal_utilities), copy(did.terminal_scopes))
end

function bind_cpt(did::DynamicInfluenceDiagram, b; slice::Symbol=:transition, kw...)
    if slice === :initial
        return _with_did_slices(did, bind_cpt(did.initial, b; kw...), did.transition)
    elseif slice === :transition
        return _with_did_slices(did, did.initial, bind_cpt(did.transition, b; kw...))
    elseif slice === :both
        return _with_did_slices(did, bind_cpt(did.initial, b; kw...),
                                bind_cpt(did.transition, b; kw...))
    end
    throw(ArgumentError("slice must be :initial, :transition, or :both, got :$slice"))
end

function bind_kernel(did::DynamicInfluenceDiagram, b; slice::Symbol=:transition, kw...)
    if slice === :initial
        return _with_did_slices(did, bind_kernel(did.initial, b; kw...), did.transition)
    elseif slice === :transition
        return _with_did_slices(did, did.initial, bind_kernel(did.transition, b; kw...))
    elseif slice === :both
        return _with_did_slices(did, bind_kernel(did.initial, b; kw...),
                                bind_kernel(did.transition, b; kw...))
    end
    throw(ArgumentError("slice must be :initial, :transition, or :both, got :$slice"))
end

function bind_utility(did::DynamicInfluenceDiagram, b; slice::Symbol=:both)
    if slice === :initial
        return _with_did_slices(did, bind_utility(did.initial, b), did.transition)
    elseif slice === :transition
        return _with_did_slices(did, did.initial, bind_utility(did.transition, b))
    elseif slice === :both
        return _with_did_slices(did, bind_utility(did.initial, b),
                                bind_utility(did.transition, b))
    end
    throw(ArgumentError("slice must be :initial, :transition, or :both, got :$slice"))
end

# Validation
############

function validation_errors(did::DynamicInfluenceDiagram)
    errs = Exception[]
    ini = syntax(did.initial)
    tr = syntax(did.transition)
    append!(errs, validation_errors(ini; closed=true, unique_names=true))
    append!(errs, validation_errors(tr; closed=false, unique_names=true))
    isempty(errs) || return errs

    cur = Set(current_variables(did))
    for x in variable_names(tr)
        base, k = lag_of(x)
        if k == 0
            if !is_decision(tr, x) && !has_mechanism(tr, x)
                push!(errs,
                      DynamicTemplateError(:missing_mechanism, x,
                                           "current chance variable of the transition has no mechanism"))
            end
            continue
        end
        has_mechanism(tr, x) &&
            push!(errs,
                  DynamicTemplateError(:lagged_mechanism, x,
                                       "lagged variable must not have a mechanism"))
        is_decision(tr, x) &&
            push!(errs,
                  DynamicTemplateError(:lagged_decision, x,
                                       "lagged variable must not be a decision"))
        if !(base in cur)
            push!(errs,
                  DynamicTemplateError(:unknown_base, x,
                                       "its base :$base is not a current variable of the transition"))
            continue
        end
        k == 1 ||
            push!(errs,
                  DynamicTemplateError(:lag, x,
                                       "2-slice DynamicInfluenceDiagram supports lag 1 only, got lag $k"))
        states(tr, x) == states(tr, base) ||
            push!(errs,
                  DynamicTemplateError(:states, x,
                                       "states differ from those of :$base in the transition"))
    end

    expected = sort!(collect(cur))
    actual = sort!(copy(variable_names(ini)))
    if expected != actual
        missing_ = setdiff(expected, actual)
        extra = setdiff(actual, expected)
        offender = isempty(missing_) ? first(extra) : first(missing_)
        push!(errs,
              DynamicTemplateError(:initial_variables, offender,
                                   "initial diagram must have the exact current variables of the transition; missing $(missing_), unexpected $(extra)"))
        return errs
    end
    for x in actual
        states(ini, x) == states(tr, x) ||
            push!(errs,
                  DynamicTemplateError(:states, x,
                                       "states in the initial diagram differ from those of :$x in the transition"))
    end
    return errs
end

function validate(did::DynamicInfluenceDiagram; semantics::Bool=false,
                  atol::Real=BayesianNetworks.DEFAULT_ATOL)
    errs = validation_errors(did)
    isempty(errs) || throw(first(errs))
    validate(did.initial; closed=true, unique_names=true, semantics=semantics, atol=atol)
    validate(did.transition; closed=false, unique_names=true, semantics=semantics,
             atol=atol)
    return nothing
end

# Unrolling
###########

function _did_unrolled_var(x::Symbol, t::Integer)
    return variable_at(first(lag_of(x)), t - last(lag_of(x)))
end

function _did_unrolled_mech_name(mname::Symbol, target_var::Symbol, t::Integer)
    mname == Symbol(target_var, "_mechanism") &&
        return Symbol(variable_at(target_var, t), "_mechanism")
    return variable_at(mname, t)
end

function _did_rename_kernel(k::FiniteKernel, t::Integer)
    dom = FiniteSpace(FiniteAxis[FiniteAxis(_did_unrolled_var(a.name, t), a.labels)
                                 for a in factors(k.dom)])
    codom = FiniteSpace(FiniteAxis[FiniteAxis(_did_unrolled_var(a.name, t), a.labels)
                                   for a in factors(k.codom)])
    return FiniteKernel(dom, codom, k.table; check=false)
end

function _did_discount_utility(u::TabularUtility, t::Integer, gamma_pow::Float64)
    renamed_axes = FiniteAxis[FiniteAxis(_did_unrolled_var(a.name, t), a.labels)
                              for a in u.scope]
    return TabularUtility(renamed_axes, gamma_pow .* u.table)
end

function _did_discount_utility(u::FunctionUtility, t::Integer, gamma_pow::Float64)
    sc = Symbol[_did_unrolled_var(v, t) for v in scope(u)]
    f = u.f
    return FunctionUtility(sc, (args...) -> gamma_pow * f(args...))
end

function _add_did_slice!(out::InfluenceDiagram,
                         ks::Dict{KernelRef,FiniteKernel},
                         us::Dict{Symbol,AbstractUtility},
                         tm::InfluenceDiagramModel,
                         t::Integer,
                         gamma_pow::Float64)
    syn = syntax(tm)
    for v in variables(syn)
        uname = _did_unrolled_var(variable_name(syn, v), t)
        has_variable(out, uname) && continue
        add_variable!(out, uname; states=states(syn, v), space_ref=space_ref(syn, v))
    end

    for mech in mechanisms(syn)
        tx_orig = variable_name(syn, target(syn, mech))
        tx = _did_unrolled_var(tx_orig, t)
        ins = Symbol[_did_unrolled_var(variable_name(syn, p), t) for p in inputs(syn, mech)]
        mname = _did_unrolled_mech_name(mechanism_name(syn, mech), tx_orig, t)
        old_ref = kernel_ref(syn, mech)
        has_k = old_ref isa NamedRef && haskey(kernels(tm), old_ref)
        new_ref = if old_ref isa PointMassRef
            old_ref
        elseif old_ref isa NamedRef
            NamedRef(string(mname))
        elseif old_ref isa PolicyRef
            PolicyRef(variable_at(old_ref.decision, t))
        else
            NoRef()
        end
        add_mechanism!(out, tx; inputs=ins, name=mname, kernel_ref=new_ref)
        if has_k
            ks[new_ref] = _did_rename_kernel(kernels(tm)[old_ref], t)
        end
    end

    slice_ds = Symbol[]
    for d in decision_order(syn)
        dname = variable_at(decision_name(syn, d), t)
        av = _did_unrolled_var(variable_name(syn, decision_variable(syn, d)), t)
        info = Symbol[_did_unrolled_var(variable_name(syn, iv), t)
                      for iv in decision_information(syn, d)]
        add_decision!(out, av; information=info, name=dname)
        push!(slice_ds, dname)
    end
    for (e, l) in precedences(syn)
        add_precedence!(out,
                        variable_at(decision_name(syn, e), t) => variable_at(decision_name(syn,
                                                                                           l),
                                                                             t))
    end

    for u in utilities(syn)
        orig_uname = utility_name(syn, u)
        uname = variable_at(orig_uname, t)
        sc = Symbol[_did_unrolled_var(v, t) for v in utility_scope_names(syn, u)]
        has_u = haskey(bound_utilities(tm), orig_uname)
        new_ref = has_u ? NamedRef(string(uname)) : utility_ref(syn, u)
        add_utility!(out, uname; scope=sc, utility_ref=new_ref)
        if has_u
            us[uname] = _did_discount_utility(bound_utilities(tm)[orig_uname], t, gamma_pow)
        end
    end
    return slice_ds
end

"""
    unroll(did::DynamicInfluenceDiagram, horizon::Integer = did.horizon;
           no_forgetting::Bool = did.no_forgetting) -> InfluenceDiagramModel

Unroll `did` into a standard finite-horizon [`InfluenceDiagramModel`](@ref) over slices
``t = 1, \\dots, \\text{horizon}`` with time-indexed names (`:State_1`, `:Action_1`,
`:State_2`, ...), inter-slice transition CPTs, temporal decision precedences, preserved
no-forgetting information arcs (when `no_forgetting = true`), and discounted stage
utilities ``\\gamma^{t-1} U_t`` (plus any terminal utilities at slice `horizon`, scaled
by ``\\gamma^{\\text{horizon}-1}``).

The returned model wraps a valid standard [`InfluenceDiagram`](@ref) (`syntax(um)`) that
can be validated with [`validate`](@ref) and solved directly by [`optimize`](@ref).
Throws `HorizonError` if `horizon < 1`.
"""
function unroll(did::DynamicInfluenceDiagram, H::Integer=did.horizon;
                no_forgetting::Bool=did.no_forgetting)
    H_int = Int(H)
    H_int >= 1 || throw(HorizonError(H_int, 1, 1))
    validate(did)

    out = InfluenceDiagram()
    ks = Dict{KernelRef,FiniteKernel}()
    us = Dict{Symbol,AbstractUtility}()

    prev_ds = _add_did_slice!(out, ks, us, did.initial, 1, 1.0)
    for t in 2:H_int
        gamma_pow = did.discount^(t - 1)
        curr_ds = _add_did_slice!(out, ks, us, did.transition, t, gamma_pow)
        if !isempty(prev_ds) && !isempty(curr_ds)
            add_precedence!(out, last(prev_ds) => first(curr_ds))
        end
        prev_ds = curr_ds
    end

    # Optional terminal utilities applied at the final slice H_int.
    if !isempty(did.terminal_utilities)
        term_pow = did.discount^(H_int - 1)
        for tname in sort!(collect(keys(did.terminal_utilities)))
            u_obj = did.terminal_utilities[tname]
            sc = Symbol[variable_at(v, H_int) for v in did.terminal_scopes[tname]]
            uname = haskey(us, tname) ? variable_at(tname, H_int) : tname
            add_utility!(out, uname; scope=sc, utility_ref=NamedRef(string(uname)))
            us[uname] = _did_discount_utility(u_obj, H_int, term_pow)
        end
    end

    if no_forgetting
        out = with_no_forgetting(out)
    end

    ex = Dict{Symbol,Any}(UNROLLED_EXTRA => Dict{Symbol,Any}(:horizon => H_int,
                                                             :discount => did.discount,
                                                             :variables => current_variables(did),
                                                             :no_forgetting => no_forgetting))
    return InfluenceDiagramModel(out; kernels=ks, utilities=us, extras=ex)
end

"""
    solve_dynamic(did::DynamicInfluenceDiagram, horizon::Integer = did.horizon;
                  backend::DecisionBackend = DecisionVariableElimination(),
                  no_forgetting::Bool = did.no_forgetting,
                  atol::Real = DEFAULT_ATOL, kwargs...) -> DecisionSolution

Unroll `did` over `horizon` stages via [`unroll`](@ref) and solve for the optimal
time-indexed [`Strategy`](@ref) and maximal discounted expected utility using `backend`
([`DecisionVariableElimination`](@ref) by default, or [`ExhaustivePolicySearch`](@ref),
[`BranchAndBoundPolicySearch`](@ref), or [`MixedIntegerPolicySearch`](@ref)).

Returns a [`DecisionSolution`](@ref) whose `strategy` holds the optimal policy for every
time-indexed decision (`:Action_1`, `:Action_2`, ..., `:Action_H`), whose
`expected_utility` is the maximal discounted expected utility, and whose `diagnostics`
additionally records `horizon` and `discount`.
"""
function solve_dynamic(did::DynamicInfluenceDiagram, H::Integer=did.horizon;
                       backend::DecisionBackend=DecisionVariableElimination(),
                       no_forgetting::Bool=did.no_forgetting,
                       atol::Real=BayesianNetworks.DEFAULT_ATOL,
                       kwargs...)
    um = unroll(did, H; no_forgetting=no_forgetting)
    sol = optimize(um, backend; atol=atol, kwargs...)
    diag = merge(sol.diagnostics, (; horizon=Int(H), discount=did.discount))
    return DecisionSolution(sol.expected_utility, sol.strategy, diag)
end

# Canonical ecological sequential harvest / monitoring example
##############################################################

"""
    sequential_harvest_did(; discount = 0.9, horizon = 3, monitoring = false) -> DynamicInfluenceDiagram

A canonical ecological sequential harvest-management [`DynamicInfluenceDiagram`](@ref):

- State `Stock` (`:low`, `:high`) evolves stochastically given `(Stock[t-1], Harvest[t-1])`:
  conserving when `:low` promotes recovery (`P(high) = 0.65`), whereas harvesting when
  `:low` risks persistent depletion (`P(high) = 0.05`).
- Decision `Harvest` (`:conserve`, `:harvest`) is informed by `Stock` directly when
  `monitoring = false` (a finite-horizon MDP), or by a noisy observation node `Survey`
  (`:poor`, `:good`) when `monitoring = true` (a finite-horizon POMDP with perfect recall).
- Stage utility `Yield(Stock, Harvest)` balances immediate harvest payoff (`12` at `:low`,
  `30` at `:high`) against standing-stock conservation value (`0` at `:low`, `5` at `:high`),
  discounted by `discount` per stage.
"""
function sequential_harvest_did(; discount::Real=0.9, horizon::Integer=3,
                                monitoring::Bool=false)
    # Transition CPT P(Stock_t | Stock_{t-1}, Harvest_{t-1})
    trans = zeros(2, 2, 2)
    trans[1, 1, :] = [0.35, 0.65]  # low, conserve -> recovers with 0.65
    trans[1, 2, :] = [0.95, 0.05]  # low, harvest  -> stays low with 0.95
    trans[2, 1, :] = [0.05, 0.95]  # high, conserve -> stays high with 0.95
    trans[2, 2, :] = [0.55, 0.45]  # high, harvest  -> drops to low with 0.55

    # Stage utility Yield(Stock, Harvest)
    yield_tbl = [0.0 12.0; 5.0 30.0]

    if !monitoring
        ini_id = influence_diagram(:Stock => [:low, :high],
                                   :Harvest => [:conserve, :harvest];
                                   decisions=[:Harvest => :Stock],
                                   utilities=[:Yield => (:Stock, :Harvest)])
        tr_id = influence_diagram(:Stock => [:low, :high],
                                  :Harvest => [:conserve, :harvest],
                                  lagged(:Stock, 1) => [:low, :high],
                                  lagged(:Harvest, 1) => [:conserve, :harvest];
                                  mechanisms=[:Stock => (lagged(:Stock, 1),
                                                         lagged(:Harvest, 1))],
                                  decisions=[:Harvest => :Stock],
                                  utilities=[:Yield => (:Stock, :Harvest)],
                                  closed=false)
        did = DynamicInfluenceDiagram(ini_id, tr_id; discount=discount, horizon=horizon)
        did = bind_cpt(did, :Stock => [0.4, 0.6]; slice=:initial)
        did = bind_cpt(did, :Stock => trans; slice=:transition)
        return bind_utility(did, :Yield => yield_tbl; slice=:both)
    else
        # Noisy ecological survey: P(Survey | Stock)
        survey_cpt = [0.85 0.15; 0.20 0.80]
        ini_id = influence_diagram(:Stock => [:low, :high],
                                   :Survey => [:poor, :good],
                                   :Harvest => [:conserve, :harvest];
                                   mechanisms=[:Survey => :Stock],
                                   decisions=[:Harvest => :Survey],
                                   utilities=[:Yield => (:Stock, :Harvest)])
        tr_id = influence_diagram(:Stock => [:low, :high],
                                  :Survey => [:poor, :good],
                                  :Harvest => [:conserve, :harvest],
                                  lagged(:Stock, 1) => [:low, :high],
                                  lagged(:Survey, 1) => [:poor, :good],
                                  lagged(:Harvest, 1) => [:conserve, :harvest];
                                  mechanisms=[:Stock => (lagged(:Stock, 1),
                                                         lagged(:Harvest, 1)),
                                              :Survey => :Stock],
                                  decisions=[:Harvest => :Survey],
                                  utilities=[:Yield => (:Stock, :Harvest)],
                                  closed=false)
        did = DynamicInfluenceDiagram(ini_id, tr_id; discount=discount, horizon=horizon)
        did = bind_cpt(did, [:Stock => [0.4, 0.6], :Survey => survey_cpt]; slice=:initial)
        did = bind_cpt(did, [:Stock => trans, :Survey => survey_cpt]; slice=:transition)
        return bind_utility(did, :Yield => yield_tbl; slice=:both)
    end
end
