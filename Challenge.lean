module

public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

/-!
# A finite Hilbert 2-class field tower at rank four

In §7 of *Tours de corps de classes et estimations de discriminants*
(1978), Jacques Martinet asks for the least rank from which all imaginary
quadratic fields have an infinite Hilbert 2-class field tower. He gives
the bounds four and five. This example rules out four.

The ordinary ideal class group modulo squares is an elementary abelian
2-group. Its order equals the number of elements killed by squaring,
so order sixteen means rank four in Martinet's convention.

Inside an algebraic closure of the base field, a single finite unramified
Galois 2-extension contains every finite unramified Galois 2-extension.
Unramifiedness is required at every maximal ideal, including those above
2. There are no real places. The Galois group has derived length at most
three, so at most three steps of the tower can be strict.

This is the independent Comparator specification. The proof in Solution
imports the mathematical development and has no dependency on this file.
-/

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
          L ≤ E := by
  sorry
