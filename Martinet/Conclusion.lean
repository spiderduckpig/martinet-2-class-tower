module

public import Martinet.Derived
public import Martinet.Field
public import Martinet.RankDiscr
public import Martinet.RankFinrank
public import Martinet.TowerBound
public import Martinet.Unramified

@[expose] public section

/-!
# Combining the arithmetic and the finite group bound

This module isolates the one use of global class field theory. The
following module supplies the degree bound from global reciprocity.
-/

open scoped NumberField
namespace Martinet

/-- The concrete example with the unramified abelian degree bound
as the only outstanding input. -/
theorem counterexample_of_degree_bound (hAb : AbelianDegreeBound) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Algebra.IsQuadraticExtension ℚ K ∧
      NumberField.IsTotallyComplex K ∧
      (∃ t : K, t ^ 2 = -766227) ∧
      NumberField.discr K = -766227 ∧
      Nat.card (ClassGroup (𝓞 K) ⧸ (powMonoidHom (α := ClassGroup (𝓞 K)) 2).range) = 2 ^ 4 ∧
      ∃ E : IntermediateField K (AlgebraicClosure K),
        FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
        (∀ (P : Ideal (𝓞 E)) (_ : P.IsMaximal), Algebra.IsUnramifiedAt (𝓞 K) P) ∧
        derivedSeries Gal(E/K) 3 = ⊥ ∧
        ∀ L : IntermediateField K (AlgebraicClosure K),
          FiniteDimensional K L → IsGalois K L → IsPGroup 2 Gal(L/K) →
          (∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), Algebra.IsUnramifiedAt (𝓞 K) P) →
          L ≤ E := by
  obtain ⟨K, _, _, hquad, hcomplex, hD⟩ := exists_field
  have hd := derived_length_le_three_layer K hD
  have hmax := towerLayer_unramifiedTwoTower_of_derivedSeries_eq_bot hAb hd
  have hder := hd _ hmax
  let E := unramifiedTwoTower K
  obtain ⟨hf, hg, hp, hu⟩ := hmax
  have : NumberField E := NumberField.of_module_finite K E
  refine ⟨K, inferInstance, inferInstance, hquad, hcomplex, hD, discr_eq hD,
    card_classGroup_mod_squares hD, E, hf, hg, hp, (finiteUnramified_iff K E).mp hu,
    hder, ?_⟩
  intro L hL hgal h2 hun
  have : NumberField L := NumberField.of_module_finite K L
  exact le_sSup (s := {F | TowerLayer K F}) (a := L)
    ⟨hL, hgal, h2, (finiteUnramified_iff K L).mpr hun⟩

end Martinet
