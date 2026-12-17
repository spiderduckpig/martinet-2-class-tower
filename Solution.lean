module

public import Martinet

@[expose] public section

open scoped NumberField

/-- The field of discriminant −766227 has 2-class rank four and a finite
maximal unramified pro-2 extension of derived length at most three. -/
theorem Martinet.rank_four_finite_tower :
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
  Martinet.counterexample
