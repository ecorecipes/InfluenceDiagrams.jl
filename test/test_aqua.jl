using Aqua
using InfluenceDiagrams
using Test

@testset "Aqua quality checks" begin
    # InfluenceDiagrams intentionally defines `BayesianNetworkInference.scope` on
    # `EcologicalInterfaces.FunctionUtility` (sibling ecorecipes packages that do not
    # depend on each other).
    Aqua.test_all(InfluenceDiagrams; piracies = (; treat_as_own = [FunctionUtility]))
end
