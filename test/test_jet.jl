using JET
using InfluenceDiagrams
using Test

@testset "JET static analysis" begin
    JET.test_package(InfluenceDiagrams; target_modules = (InfluenceDiagrams,), toplevel_logger = nothing)
end
