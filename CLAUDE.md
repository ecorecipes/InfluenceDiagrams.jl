# InfluenceDiagrams.jl

Influence diagrams over compositional Bayesian networks: decisions, information sets, utilities, policies, expected utility, decision variable elimination, and value of information.

## Place in the ecosystem

Dependency order (arrows = depends on):
EcologicalBayesianNetworks → InfluenceDiagrams → BayesianNetworkInference → BayesianNetworks →
FiniteKernels,
and BayesianNetworks → BayesianNetworkFormats. Since ADR 0009 this package uses no Catlab
either: schemas are ACSets `BasicSchema` values, graphs are Graphs.jl's, and `to_graphviz`
and `Graphviz` are `BayesianNetworks.jl`'s.
This package depends on: FiniteKernels BayesianNetworkFormats BayesianNetworks BayesianNetworkInference.
Ecosystem dependencies are resolved via GitHub URL `[sources]` in `Project.toml` (Julia ≥ 1.13);
only `proofs/lakefile.toml` path-requires `../../BayesianNetworks.jl/proofs`. Do not edit sibling packages from here;
record API gaps instead.

## Layout

- `src/schemas.jl`: `SchInfluenceDiagram <: SchBayesNet` (normative; a second hand-written copy of the same schema lives in the Lean project, and the two are *checked to agree* against `proofs/schemas/influence_diagram.schema.json` -- neither is generated from the other), `InfluenceDiagram`, migration to and from `BayesNet` (`copy_parts!` over the shared objects).
- `src/construction.jl`, `src/inspection.jl`, `src/validation.jl`, `src/serialization.jl`, `src/graphics.jl`: structural layer; `validate(id; closed=true)` treats action variables as generated.
- `src/policies.jl`, `src/utilities.jl`, `src/model.jl`: `InfluenceDiagramModel` = `BayesModel{InfluenceDiagram}` + bound utilities + `Strategy`; decision operations edit the strategy, never the syntax (except `do_intervention` on an action, which removes the decision).
- `src/instantiate.jl`, `src/expected_utility.jl`: Proposition 5 and 6; the brute-force reference.
- `src/exhaustive.jl`, `src/valuation.jl`, `src/decision_elimination.jl`: the oracle and the `(φ, ψ)` division algebra with the strong elimination order `I₀ ≺ D₁ ≺ I₁ ≺ … ≺ Dₙ ≺ Iₙ`; exact only with no-forgetting, checked at run time (`IrregularDiagramError`).
  The oracle's order is `all_deterministic_strategies` (`src/model.jl`; model and syntax forms, a lazy
  iterator over `Iterators.product` of each decision's `all_deterministic_policies` in `decision_order`,
  first decision fastest, equally named decisions once); its brute-force branch iterates it, the
  value-table branch indexes the same per-decision lists. `n_deterministic_strategies` is the `BigInt`
  count. CategoricalInfluenceDiagrams' tests and vignettes enumerate strategies with it.
- `src/branch_and_bound.jl`: `BranchAndBoundPolicySearch`, exact on limited-memory diagrams without
  enumerating strategies and with no optimisation dependency. It reads the oracle's `_value_tables`
  (so it enumerates the joint states once and shares `max_states`), bounds a node by choosing the best
  action tuple for each value of the observed chance variables, branches on a policy row asked for two
  actions, starts from single policy updating, and maximises `num / den` by Dinkelbach's iteration
  because accepted kernels are not renormalised (which is also how it takes evidence: the mass is then the
  evidence's probability, and the search starts from the strategy that maximises it). It refuses a decision
  context, evidence with a negative kernel entry and unreliable products with `ArgumentError`; `SearchNodeLimitError` at `max_nodes`. Returns an optimal strategy, not
  necessarily the oracle's first. Tested against the oracle (`test/test_branch_and_bound.jl`); no Lean
  proof covers it. The origin note at the top of the file (DecisionProgramming.jl's problem class, no
  shared code) stays.
- `src/mixed_integer.jl` and `ext/InfluenceDiagramsJuMPExt.jl`: `MixedIntegerPolicySearch(optimizer)`, the
  programme on the junction-tree polytope (Parmentier et al. 2020; the RJT model of DecisionProgramming.jl,
  written independently from the papers; the origin note stays). The core file has the backend type,
  `rooted_junction_tree` (pure, exported, property-tested) and the `optimize` method, which checks the
  preconditions and throws `ArgumentError` when the extension is not loaded; the extension states and
  solves the programme. **JuMP is a weak dependency and, with HiGHS, a test dependency only**: never
  move either to `[deps]`. It maximises `Σ P U` (kernels accepted within `atol` are not renormalised, so
  the strategy can differ from the oracle's by a tolerance-sized amount), reports this package's
  `expected_utility` of the returned strategy when the joint has at most `max_states` states
  (`diagnostics.verified`) and the solver's objective otherwise, refuses evidence and a context, and
  throws `MixedIntegerSolverError` unless the solver proves an optimum. No Lean proof covers it.
  `ParmentierEtAl2020` and `HerralaEtAl2024` were added to `docs/src/references.bib` and
  `vignettes/references.bib` here; the canonical workspace copy needs them too.

## No-forgetting, and why `validate` does not require it

A diagram has **no-forgetting** (perfect recall) when everything known at a decision is still known at every later
one: for `D_k ≺ D_l`, `I_{D_l} ⊇ I_{D_k} ∪ {A_{D_k}}`. Shachter (1986) reserves **regular** for the weaker property
that a directed path runs through all the decisions; the two terms are kept apart in code and prose, and "regular"
is not used as a synonym for no-forgetting.

Decision variable elimination is exact only under no-forgetting. The choice made here (and it is a choice) is
**not** to make it a validity condition: a diagram that forgets is a well-formed limited-memory influence diagram
(Lauritzen and Nilsson, 2001) that `ExhaustivePolicySearch` solves exactly, so `validate` accepts it. Instead:

- `no_forgetting_arcs(id)` reports the missing arcs as `decision => variable` pairs, `is_no_forgetting` is the
  predicate, and `with_no_forgetting` returns the repaired diagram or model (dropping the policies whose signature
  changed);
- `DecisionVariableElimination` throws `IrregularDiagramError` at run time, and its message names both ways out
  (`with_no_forgetting` or `ExhaustivePolicySearch`);
- `with_information(m, D, X)` propagates the new arc to every decision after `D` in `decision_order`, because
  SPEC §35's `info(X, D)` under perfect recall means `X` is known at every later decision. `no_forgetting = false`
  opts out and gives the single-arc, limited-memory reading. This is why
  `expected_value_of_information`/`expected_value_of_perfect_information` work with the default backend on
  sequential diagrams (`EVI(Oil → Test) = 29` on `two_stage_model`; the un-propagated reading is 24).

Note that `decision_order` linearises a partial order by part id, so two decisions with no arcs between them are
ordered but neither knows the other's action: that is a forgetting diagram, and `with_no_forgetting` is the repair.
- `src/formats_bridge.jl`, `src/examples.jl`: Netica/GeNIe/HUGIN bridge; umbrella, SPEC §46 grazing, two-stage examples;
  `used_car_buyer_model` and `pig_breeding_model(; months)`, limited-memory problems whose published answers
  (31; 726.8121, the policy and P(ill at the sale) = 0.305167 for four months, as the DecisionProgramming.jl
  documentation prints them) are targets in `test/test_published_examples.jl`: change a target only against the source.
- `src/certificates.jl`: complete version-1 DVE model-data export. Source IDs are strings;
  explicit zero-based coordinates are lexicographic, not `vec` order. Raw CPTs and actual
  diagonal factors must agree. Binary64 bits are retained; rational companions are explicit,
  complete and checked with exact nearest-even midpoint arithmetic. No silent normalization,
  intrinsic-rational inference from floats or execution-trace profile is supported.
  `solution=true` (or a `DecisionVariableElimination` backend) emits version 2: v1 fields
  unchanged plus `"solution"`, the output of `_run_decision_elimination` on the certificate's own
  cells (the `sources` hook; an exact run in `rational_exact` mode reads the companions). Policy
  entries follow the Lean label order and the exporter checks Julia's axes are that order. The
  default `solution=false` must stay byte-identical to v1 (`test/fixtures/dve-certificate-v1`).
  The certificate is an `OrderedDict{String,Any}` built in the schema's property order, and every
  nested object is a named tuple in schema order, so `JSON3.write` does not depend on Julia's
  string hashing (a `Dict` changed order in Julia 1.13; the fixtures were recaptured once).
  `OrderedDict` is the binding `BayesianNetworks` imports from OrderedCollections, taken with
  `using BayesianNetworks: OrderedDict` so that this package adds no dependency, which would
  desynchronise every manifest that pins it: keep that internal contract in step.
  Unsupported combinations are `DVEExportError(:UNSUPPORTED_SOLUTION_PROFILE)`.
- `proofs/`: the Lean model (`instantiate`, `strategyKernel`, `expectedUtility`, `Strategy.fix`,
  information enlargement). Propositions 5 and 6 and `fix_decision` = hard intervention
  are proved over the abstract finite model, not the ACSet or Julia arrays.
  `Finite/Optimization.lean` now proves exact deterministic-table mixture identities and
  global deterministic sufficiency for any finite number of independently parameterised
  decisions, including limited memory. `Finite/OptimalInformation.lean` proves attained
  optimal-value monotonicity, not merely inclusion of an equal-value strategy.
  `Finite/DVE/` now proves the actual exact finite-function bucket algorithm:
  generated no-forgetting schedules, structural probability independence, local policy
  reconstruction and realized global optimality. `Guard/Complete.lean` proves that
  every exact all-row probability diagnostic holds, including zero-outside contexts.
  Its normalized smoothing is a proof device, not part of the algorithm.
  `solveGuarded_spec` has no strict-positivity or assumed-correct-trace premise.
  Supported evidence is a nonnegative likelihood on an action-free chance-ancestral
  set; its mass is strategy independent and the checked solver rejects exactly zero
  mass. All default and Roadmap targets remain `sorry`-free. Do not conflate this
  exact-model Proposition 7 with verification of the literal Float64 arrays, reference
  resolution or the min-fill implementation.
  `Finite/OrderedPolicies.lean` defines least-state local argmax,
  reconstructs its admissible information table and proves strict `2*epsilon`
  gap stability under uniform score error. Its supplied order is state-position
  order for `Fin n`; it does not bound Float64 DVE score errors.
  `Finite/DVE/Selector.lean` parameterises the driver by its selector (`run` is the
  classical instance); for the least-state selector it proves realized optimality,
  the exact table on every row (`solveOrdered_table`) and a semantic characterization
  on rows of positive probability. `Finite/DVE/Conditioning.lean` models this package's
  sliced evidence conditioning (factors and utilities, absent variables skipped) and
  proves equal evidence mass, value and positive-probability first-label tables versus
  the likelihood factor. `Finite/DVE/PlanIndependence.lean` proves those positive-probability
  first-label tables (plain, likelihood evidence and sliced evidence) identical for any two
  elimination plans, so the min-fill order inside a strong block cannot change them.
  `Finite/DVE/Representative.lean` models `sum_out` keeping a utility that does not mention
  the summed variable on zero-probability rows (`keep`, every choice): values, masses and
  positive-probability entries are the model's (`solveRepPlanWith_kernel_eq`) and every row
  is `orderedTable` of the run's own score (`solveRepPlanOrdered_table`);
  `Finite/DVE/NearOptimalEvidence.lean` combines it with sliced evidence (`runRepSkipWith`).
  `Finite/DVE/LabelOrder.lean` compiles checked raw records (bounded unique state positions)
  to a diagram whose action order is `state_position`, and proves the entry is the
  least-position maximizer (`solveRecords_table`, `solveRepRecords_optimal`).
  `Finite/DVE/RecordsValid.lean` adds `FullValid` (every table checked; the instantiated chance
  part satisfies BN `Raw.Network.Valid`, `FullValid.chance_valid`) and the `_of_fullValid`
  versions of those theorems without the `Closed`/`IDOrder` hypotheses (no-forgetting stays one).
  `FullValid` also mirrors `validate`'s decision-precedence checks (`precedence_acyclic`: Julia's
  `information_graph` acyclic, `informationTables_acyclic_iff`; the rows alone acyclic,
  `FullValid.precedence_rank`); `NamesUnique` is the separate `unique_names = true` check.
  `Finite/DVE/JsonRecords.lean`
  decodes a parsed `write_json_influence_diagram` JSON tree into the records, faithfully
  (`decodeDiagram_eq_ok`), with round trip (`decodeDiagram_encodeDiagram`) and failure lemmas;
  `lake exe check_records` in `proofs/` prints the decoded summary and
  `BayesianNetworks.jl/proofs/scripts/check_records.jl` compares it with Julia.
  `Finite/DVE/CertificateJson.lean` decodes the `export_dve_certificate` JSON faithfully
  (`decodeCertificate_eq_ok`, round trip, in-range references) and
  `Finite/DVE/CertificateCheck.lean` decides `certificateMatches` against the decoded records;
  `certificate_solve_spec` / `certificate_tables_optimal` hold for the model the certificate's
  exact numbers define when its CPT rows sum to exactly one (rarely true of binary64 words), and
  `certificate_tables` when they are nonnegative. A v1 certificate has no policy or value.
  `Finite/DVE/SolutionJson.lean` decodes v2 too (`decodeCertificateV2_eq_ok`, round trip, coverage
  and in-range references; `decodeAnyCertificate` reads v1 exactly as before and rejects either
  version with the other's key count). `Finite/DVE/SolutionRun.lean` computes the exact run on the
  certificate's numbers over `ℚ` on tables (`exactRun_spec`: equal to the real run with the
  representative `keepOfT`, Julia's `sum_out` branch read off the source), and
  `Finite/DVE/SolutionCheck.lean` decides `solutionMatches` (exact Julia runs: actions, scores and
  value equal) and `solutionWithin τ τv` (binary64 runs). `recorded_solution_optimal`: under
  `solutionMatches` Julia's recorded strategy and value are the run's, optimal when exactly
  normalised; `recorded_solution_approx_optimal` the `certificate_approx_optimal` bound;
  `recorded_binary64_approx_optimal` the value within `τv + e` and per-row loss `τ`, the strategy
  bound when the actions agree; `recorded_binary64_near_optimal` the strategy within
  `2 e + nd * τ` of the reference optimum whether or not they agree (`nd` decisions; the step
  invariant `TolInv` of `Finite/DVE/NearOptimal.lean`: a score is a conditional expected utility
  given the row, so a `τ`-maximizer loses at most `τ` per decision), `nd * τ` when exactly
  normalised. Hard evidence: `Finite/DVE/SolutionEvidence.lean` computes the run on the data
  sliced at the `evidence.hard` rows (`exactRunC_spec`) and `SolutionCheckEvidence.lean` decides
  `solutionMatchesE` / `solutionWithinE` on Julia's order with the observed variables put back;
  `recorded_solution_optimal_evidence`, `recorded_solution_approx_optimal_evidence` and
  `recorded_binary64_near_optimal_evidence` are the same results for the conditional problem
  (`conditionalEU`, `conditionalOptimalValue`) at positive evidence mass, which the run's
  positive final mass implies. `lake exe check_certificate` runs the checkers.
  `Finite/DVE/Approximate.lean` and `CertificateApprox.lean` drop exact normalization:
  `certificate_approx_optimal` (matching, nonnegative, `certificateEpsilon c < 1`, the largest
  `|row sum - 1|` over `ℚ`) bounds the exact run on the certificate's numbers by
  `2 n (((1 + ε) / (1 - ε)) ^ n - 1) Umax` below the optimum of the row-normalised model
  (`certNormKernel`, a reference: the decimal model Julia rounded is not recorded); gap `0` when
  `ε = 0`. Not the unnormalised-score argument: the ratio-storing run does not maximise that
  score. Still not about Julia's Float64 run; `check_certificate` prints `ε`, `n`, `Umax`, gap. Not proved:
  `Lean.Json.parse`, Julia's JSON3/ACSets writer and `export_dve_certificate` (trusted),
  that Julia's action axis follows `state_position` (a test pins it, the cross-check agrees on
  fixtures), and Float64 rounding (near-ties that rounding
  creates or breaks); signed zeros now tie as reals and non-finite utilities are rejected.
  Follow the proof README's build, audit and rendering rules when extending this layer.

## Invariants that must not be broken

- Structural syntax (ACSets) and numerical semantics (kernels, utilities) stay separate; CPT arrays are never ACSet attributes.
- Parent / input order is explicit (`input_position`, `information_position`, `utility_position`) and total. Never rely on part-id order.
- Axis conventions: user-facing CPTs are `(parents..., child)` normalised over the last axis; FinStoch kernels internally are outputs-first. Convert with the documented `permutedims`, never by hand. Policy kernels are `⊗ I_D → A_D` with `I_D` in `information_position` order.
- Information arcs are never causal arcs: `InformationInput` and `Input` are different objects, `variable_graph` ignores information, and only `instantiate` turns an information set into the inputs of a policy mechanism.
- Observation (`observe`), intervention (`do_intervention`) and fixing a decision (`fix_decision`) are different operations and stay different. Evidence never sits on an action variable: an action has no chance mechanism, so there is nothing to condition. `observe` refuses it and `validate(::InfluenceDiagramModel)` (hence `_check_solvable` and both backends) throws `EvidenceOnActionError`.
- No-forgetting is a solver precondition, not a validity condition (see above). Do not add it to `validate`.
- `validate`, `instantiate`, `expected_utility` and `optimize` thread the kernel-normalisation `atol` through the joint/conditional oracle as well as validation. DVE checks no-forgetting and action-free causal ancestry of external evidence structurally; its separate probability diagnostic uses a relative tolerance per row, including arbitrarily small rows. Accepted rounded CPTs are not silently renormalized, so tolerance acceptance is not exact arithmetic.
- The valuation layer reuses BayesianNetworkInference's `_union_axes` and `_broadcastable` helpers for scope/axis agreement and alignment. Keep those internal cross-package contracts in step.
- Every optimised path is checked against a slower oracle (`joint_distribution`, exhaustive policy search) on small models; DVE ties resolve to the first action label: `argmax_table` compares with `==`, so `-0.0` and `0.0` tie as the reals they are, and every backend rejects a NaN or infinite utility (`UtilityScopeError`). Ties that Float64 rounding creates or breaks remain an approximation; `stable=true` compares exact rationals.
- Models are immutable values: every operation returns a new model.
- Decision contexts (`src/context.jl`): `DecisionContext(; prior, terminal)` is a joint prior over the
  exogenous variables (no mechanism, not an action; the prior must list exactly those) and a terminal
  utility (variables may repeat, read on the diagonal), taken by `expected_utility` and
  `optimize(m, ::ExhaustivePolicySearch)` through `context`. Only then may a model be open
  (`_check_solvable` relaxes `closed` under a context, nothing else). The value tables carry the
  prior as a factor and the terminal as a utility, and multiply the prior's mass back into
  `num / den`, so a prior accepted within `atol` is never renormalised; the reference (`brute_force`, `stable`) fixes the
  exogenous variables per prior state with `do_intervention`. Evidence or DVE with a context is
  `ArgumentError`. `nothing` or an empty context takes the unchanged path, operation for operation.
  CategoricalInfluenceDiagrams' `contextual_optimize` delegates to it: keep the semantics in step.
- Evidence mass (ADR 0014): `ImpossibleEvidenceError` means probability exactly zero. The rule the
  three packages share: a binary64 run is untrusted if its final mass is not a normal positive number,
  or if any product it computed from operands that are all nonzero has magnitude below `floatmin`,
  whether subnormal or rounded to 0.0 (a structural zero does not count, whatever the order). The
  Float64 DVE run checks every product through `_checked_product` (the `product` hook of `_combine`
  and `_sum_out`; the public `combine`/`sum_out` arithmetic is unchanged) and throws the internal
  `_UnresolvedDecisionMass`; `_exact_rerun` repeats the schedule in `Rational{BigInt}`
  (`exact_fallback = true`). The value-table exhaustive search falls back to per-strategy scoring
  when a product is unreliable.
- Tolerated negative entries (ADR 0014 decision 4, as BayesianNetworks' `marginal` states it): with
  evidence, an entry takes part when it lies on a configuration consistent with the evidence whose
  entries are all nonzero (an action value counts as consistent: some strategy reaches it). When one
  takes part, a mass not above `_joint_atol(atol, n)` or a negative posterior cell raises
  `IndeterminatePosteriorError`; `atol` is the normalisation tolerance (never DVE's constancy `atol`)
  and `n` the number of variables, as in the instantiated network. A prior is exempt. DVE decides
  "takes part" and the signs by Boolean support eliminations over its own `elim` schedule, never by
  enumeration. The exact rerun accepts tolerated entries and applies the same rule to exact values,
  which departs from ADR 0014/0016's "the fallback refuses any negative entry"; `stable=true` keeps
  `FactorDomainError` (ADR 0015). Without evidence the search can beat DVE by a tolerance-sized amount
  on an information row of negative mass (it maximizes the signed sum); the randomized test bounds
  the gap. `_has_negative_entry` reads only the kernels mechanisms reference, not ones an
  intervention replaced.

## Vignettes

01 influence diagrams, 02 policies and expected utility, 03 exhaustive vs DVE, 04 value of
information, 05 composing ecology and management, 06 exact arithmetic for decisions
(`stable=true`: agrees with the Float64 path on the policy in 1200 random cases and differs
only in the last places of the value; the default falls back to it automatically when the
evidence mass underflows, ADR 0014). `ImpossibleEvidenceError` is BayesianNetworks' type: this package
raises it and re-exports it, and must never define a second one (ADR 0012).

## Commands

```sh
julia --project -e 'using Pkg; Pkg.instantiate(); Pkg.test()'   # the test suite
julia --project=docs docs/make.jl                                 # build docs locally
cd vignettes && quarto render                                     # render vignettes to html/gfm/pdf (julia engine; PDF needs lualatex + ../fonts/JuliaMono)
julia scripts/sync_vignettes.jl [--check]                         # copy vignettes into docs/src/tutorials
cd proofs && lake build --wfail && make audit && lake exe emit_schema --check
```

## Files not to edit by hand

- `docs/src/tutorials/` is generated by `scripts/sync_vignettes.jl`.
- `vignettes/*/*.md`, `*.html`, `*.pdf` and `*_files/` are quarto output; edit the `.qmd`.
- `proofs/schemas/*.json` is emitted by the Lean project; edit the Lean source.

## Style

Formatted with `Runic.jl` (`julia --project=@runic -m Runic --inplace .`); docstrings on every exported name, which `test/test_docstrings.jl` enforces; the docs
build is strict (no `warnonly`), so a docstring left out of the manual or a broken `@ref` fails it; typed
exceptions with variable names in the message, following ADR 0013: they live in `src/errors.jl` and subtype
the nearest root (`FiniteKernelsError`, `BayesianNetworkFormatsError` or `BayesNetError`), invalid arguments
and keywords raise `ArgumentError`, typed errors from a lower package pass through unchanged and documented, content read from a file, document or manifest is checked before it is converted and raises the package's typed error (ADR 0015: never catch the `MethodError` or `InexactError` of an unchecked conversion),
and another package's type is named as a code span, never with `@ref`; no emojis in code or docs.
