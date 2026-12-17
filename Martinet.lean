module

public import Martinet.Conclusion
public import Martinet.Tower

@[expose] public section

/-!
# A finite 2-class field tower in 2-rank four

We exhibit a quadratic field of discriminant −766227 with no real
places. Its ideal class group modulo squares has order 16. The largest
unramified pro-2 extension is a finite Galois extension with third
derived subgroup trivial.
-/

open scoped NumberField

namespace Martinet

/-- For every model of the given quadratic field, the compositum of all
finite unramified Galois 2-extensions is finite and has derived length
at most three. The vector space dimension is the ordinary class 2-rank. -/
theorem field_result (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (hD : ∃ t : K, t ^ 2 = -766227) :
    NumberField.IsTotallyComplex K ∧ NumberField.discr K = -766227 ∧
      Module.finrank (ZMod 2) (ClassGroupModSquares K) = 4 ∧
      TowerLayer K (unramifiedTwoTower K) ∧
      derivedSeries Gal(↥(unramifiedTwoTower K)/K) 3 = ⊥ := by
  have hc := totallyComplex_of_radicand hD
  have hd := derived_length_le_three_layer K hD
  have hmax := towerLayer_unramifiedTwoTower_of_derivedSeries_eq_bot abelianDegreeBound hd
  exact ⟨hc, discr_eq hD, classGroup_twoRank_eq_four hD, hmax, hd _ hmax⟩

/-- A counterexample to the assertion that 2-class rank four forces
an infinite Hilbert 2-class field tower for imaginary quadratic fields.
All notions in the statement are from Mathlib. The final universal
property expresses maximality among all finite unramified Galois
2-extensions inside a fixed algebraic closure. -/
theorem counterexample :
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
          L ≤ E :=
  counterexample_of_degree_bound abelianDegreeBound

end Martinet
