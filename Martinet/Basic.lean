module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # Finite quotients and the full unramified 2-extension -/

noncomputable section
open scoped NumberField

namespace Martinet

/-- The rational primes, ordered by the cyclic Frobenius pattern. -/
def ramPrime : Fin 5 → ℕ := ![31, 7, 107, 11, 3]

/-- All finite primes have trivial relative inertia. -/
def FiniteUnramified (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsMaximal → P.inertia Gal(L/K) = ⊥

/-- A finite Galois unramified 2-extension inside the algebraic closure. -/
def TowerLayer (K : Type) [Field K] (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ IsPGroup 2 Gal(L/K) ∧ FiniteUnramified K L

/-- The compositum of every finite Galois unramified 2-extension.
The base fields considered in the theorem have no real embeddings. -/
def unramifiedTwoTower (K : Type) [Field K] : IntermediateField K (AlgebraicClosure K) :=
  sSup {L | TowerLayer K L}

/-- The finite absolute Galois group statement used after adjoining the five radicals. -/
def AbsoluteBound : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    IsPGroup 2 Gal(M/ℚ) →
    ∀ r : Fin 5 → M, (∀ i, (r i)^2 = -(ramPrime i : M)) →
    (∀ P : Ideal (𝓞 M), P.IsMaximal → ∀ σ : Gal(M/ℚ), σ ∈ P.inertia Gal(M/ℚ) →
      (∀ i, σ (r i) = r i) → σ = 1) →
    derivedSeries Gal(M/ℚ) 3 = ⊥

end Martinet
