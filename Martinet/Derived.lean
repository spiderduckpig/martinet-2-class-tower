module

public import Martinet.Absolute
public import Martinet.Envelope

@[expose] public section

/-!
# Uniform derived length

The relative extension need not be normal over the rationals. The normal
closure with the five radicals adjoined is covered by the absolute bound.
-/

namespace Martinet

/-- Every finite unramified Galois 2-extension of the indicated field
has Galois group of derived length at most three. -/
theorem derived_length_le_three (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension ℚ K]
    [IsGalois K L] (hD : ∃ t : K, t ^ 2 = -766227)
    (h2 : IsPGroup 2 Gal(L/K)) (hu : FiniteUnramified K L) :
    derivedSeries Gal(L/K) 3 = ⊥ :=
  relative_bound absolute_bound K L hD h2 hu

/-- Formulation for all the finite layers inside one algebraic closure. -/
theorem derived_length_le_three_layer (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (hD : ∃ t : K, t ^ 2 = -766227)
    (L : IntermediateField K (AlgebraicClosure K)) (hL : TowerLayer K L) :
    derivedSeries Gal(L/K) 3 = ⊥ := by
  obtain ⟨hfin, hgal, h2, hu⟩ := hL
  have : NumberField L := NumberField.of_module_finite K L
  exact derived_length_le_three K L hD h2 hu

end Martinet
