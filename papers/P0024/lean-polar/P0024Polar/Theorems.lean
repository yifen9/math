module

public import B0139.Polarization.Outputs
public import B0139.Polarization.Coding

@[expose] public section

namespace P0024Polar

open B0139

universe u

theorem thm_outputs : Statements.TriangularKroneckerOutputs.{u} := triangularKroneckerOutputs

theorem thm_frozen : Statements.RandomFrozenSetsBitError.{u} := randomFrozenSetsBitError

end P0024Polar
