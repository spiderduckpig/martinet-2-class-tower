module

public import Martinet.GroupLift

@[expose] public section

/-!
# The first three layers of the five-generator circulant

Write `b i = [x i, x (i+1)]`. The local commutation hypothesis identifies
this with `[x i, x (i+2)]` in degree two. Two Jacobi identities then reduce
all the brackets with the `b i` to their squares and a single extra class.
-/

namespace Martinet.Circulant

open scoped commutatorElement

variable {G : Type*} [Group G] {x : Fin 5 → G}

theorem five_cases : ∀ i r : Fin 5,
    r = i ∨ r = i + 1 ∨ r = i + 2 ∨ r = i + 3 ∨ r = i + 4 := by decide

theorem add11 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
theorem add12 : ∀ i : Fin 5, i + 1 + 2 = i + 3 := by decide
theorem add13 : ∀ i : Fin 5, i + 1 + 3 = i + 4 := by decide
theorem add14 : ∀ i : Fin 5, i + 1 + 4 = i := by decide
theorem add23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
theorem add32 : ∀ i : Fin 5, i + 3 + 2 = i := by decide
theorem add33 : ∀ i : Fin 5, i + 3 + 3 = i + 1 := by decide
theorem add41 : ∀ i : Fin 5, i + 4 + 1 = i := by decide

/-- A generator for each of the five degree-two classes. -/
def b (x : Fin 5 → G) (i : Fin 5) := ⁅x i, x (i + 1)⁆

theorem b_mem (x : Fin 5 → G) (i : Fin 5) : b x i ∈ L G 1 :=
  bracket_mem _ (mem_zero _)

/-- The circulant relations on the abelianized Frobenius lifts. -/
structure Rows (x : Fin 5 → G) : Prop extends Involutions x where
  row : ∀ i, q 1 ⁅x i, x (i + 2)⁆ = q 1 (b x i)

theorem rows_of_commute (hx : Involutions x) (f : Fin 5 → G)
    (hxf : ∀ i, Commute (x i) (f i))
    (hf : ∀ i, (f i)⁻¹ * (x (i + 1) * x (i + 2)) ∈ commutator G) :
    Rows x := by
  refine ⟨hx, ?_⟩
  intro i
  have he : q 0 (f i) = q 0 (x (i + 1) * x (i + 2)) := q_eq.mpr (hf i)
  have h := bracket_congr_right (x i) he
  rw [(hxf i).commutator_eq, map_one, bracket_mul_right _ _ (mem_zero _)] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm.trans (hx.self_inv (b_mem x i))

theorem Rows.swap (hr : Rows x) (u v : G) : q 1 ⁅u, v⁆ = q 1 ⁅v, u⁆ := by
  rw [← commutatorElement_inv v u, map_inv, hr.self_inv (bracket_mem v (mem_zero u))]

theorem Rows.rev_two (hr : Rows x) (i : Fin 5) :
    q 1 ⁅x (i + 2), x i⁆ = q 1 (b x i) :=
  (hr.swap _ _).trans (hr.row i)

theorem Rows.span_b (hr : Rows x) : Spans 1 (Set.range (b x)) := by
  intro P hp hs
  have hb (i : Fin 5) := hs (b x i) ⟨i, rfl⟩
  refine hr.span.step hr.span hp ?_
  rintro _ ⟨i, rfl⟩ _ ⟨r, rfl⟩
  rcases five_cases i r with rfl | rfl | rfl | rfl | rfl
  · rw [commutatorElement_self]
    exact hp.one
  · exact hb i
  · exact hp.congr (hr.row i).symm (hb i)
  · have e := hr.rev_two (i + 3)
    rw [add32] at e
    exact hp.congr e.symm (hb (i + 3))
  · have e := hr.swap (x (i + 4)) (x (i + 4 + 1))
    rw [add41] at e
    have h' := hb (i + 4)
    rw [b, add41] at h'
    exact hp.congr e h'

/-- Hall–Witt projected to degree three. -/
theorem jacobi (u v w : G) :
    q 2 ⁅u, ⁅v, w⁆⁆ * q 2 ⁅v, ⁅w, u⁆⁆ * q 2 ⁅w, ⁅u, v⁆⁆ = 1 := by
  have h := congrArg (q 2) (commutatorElement_conj_commutatorElement_mul u v w)
  rw [map_mul, map_mul, map_one,
    bracket_congr_left (central_conj (mem_zero v) u) (bracket_mem w (mem_zero u)),
    bracket_congr_left (central_conj (mem_zero u) w) (bracket_mem v (mem_zero w)),
    bracket_congr_left (central_conj (mem_zero w) v) (bracket_mem u (mem_zero v)),
    (central (bracket_mem v (bracket_mem w (mem_zero u))) _).eq] at h
  exact h

theorem Rows.inner (hr : Rows x) {i j k : Fin 5}
    (he : q 1 ⁅x j, x k⁆ = q 1 (b x i)) :
    q 2 ⁅x j, b x i⁆ = q 2 (b x i ^ 2) :=
  (bracket_congr_right (x j) he.symm).trans
    ((hr.double_bracket (hr.sq j) (mem_zero (x k))).trans (hr.square_congr he))

theorem Rows.at_zero (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x i, b x i⁆ = q 2 (b x i ^ 2) :=
  hr.inner (k := i + 1) rfl

theorem Rows.at_one (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x (i + 1), b x i⁆ = q 2 (b x i ^ 2) :=
  hr.inner (hr.swap (x (i + 1)) (x i))

theorem Rows.at_two (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x (i + 2), b x i⁆ = q 2 (b x i ^ 2) :=
  hr.inner (hr.rev_two i)

theorem Rows.vanish (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x i, b x (i + 1)⁆ = 1 := by
  have h := jacobi (x i) (x (i + 1)) (x (i + 2))
  have h₁ : ⁅x (i + 1), x (i + 2)⁆ = b x (i + 1) := by rw [b, add11]
  have h₂ : ⁅x i, x (i + 1)⁆ = b x i := rfl
  rw [h₁, h₂, bracket_congr_right _ (hr.rev_two i), hr.at_one, hr.at_two,
    mul_assoc, ← pow_two, hr.exponent (hr.square_mem (b_mem x i)), mul_one] at h
  exact h

theorem Rows.at_four (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x (i + 4), b x i⁆ = 1 := by
  simpa only [add41] using hr.vanish (i + 4)

/-- The five possible remaining brackets. -/
def aAt (x : Fin 5 → G) (i : Fin 5) := ⁅x (i + 3), b x i⁆

theorem aAt_mem (x : Fin 5 → G) (i : Fin 5) : aAt x i ∈ L G 2 :=
  bracket_mem _ (b_mem x i)

/-- A representative of the common degree-three class. -/
def a (x : Fin 5 → G) := aAt x 0

theorem a_mem (x : Fin 5 → G) : a x ∈ L G 2 := aAt_mem _ _

theorem Rows.period (hr : Rows x) (i : Fin 5) :
    q 2 (aAt x i) = q 2 (aAt x (i + 3)) := by
  have h := jacobi (x i) (x (i + 1)) (x (i + 3))
  have h₁ := hr.row (i + 1)
  have h₂ := hr.row (i + 3)
  rw [add12] at h₁
  rw [add32] at h₂
  have h₃ : ⁅x (i + 1), b x (i + 3)⁆ = aAt x (i + 3) := by rw [aAt, add33]
  rw [bracket_congr_right _ h₁, hr.vanish, one_mul, bracket_congr_right _ h₂, h₃] at h
  exact (inv_eq_of_mul_eq_one_right h).symm.trans (hr.self_inv (aAt_mem x (i + 3)))

theorem Rows.common (hr : Rows x) (i : Fin 5) : q 2 (aAt x i) = q 2 (a x) := by
  have h₃ : q 2 (aAt x 3) = q 2 (a x) := (hr.period 0).symm
  have h₁ : q 2 (aAt x 1) = q 2 (a x) := (hr.period 3).symm.trans h₃
  have h₄ : q 2 (aAt x 4) = q 2 (a x) := (hr.period 1).symm.trans h₁
  have h₂ : q 2 (aAt x 2) = q 2 (a x) := (hr.period 4).symm.trans h₄
  rcases five_cases 0 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

theorem Rows.at_three (hr : Rows x) (i : Fin 5) :
    q 2 ⁅x (i + 3), b x i⁆ = q 2 (a x) :=
  hr.common i

theorem Rows.action_a (hr : Rows x) (r : Fin 5) :
    q 3 ⁅x r, a x⁆ = q 3 (a x ^ 2) := by
  have h := hr.at_three (r + 2)
  rw [add23] at h
  exact (bracket_congr_right _ h.symm).trans
    ((hr.double_bracket (hr.sq r) (b_mem x (r + 2))).trans (hr.square_congr h))

/-- Six representatives suffice in degree three. -/
def third (x : Fin 5 → G) : Set G := {u | u = a x ∨ ∃ i, u = b x i ^ 2}

theorem Rows.span_third (hr : Rows x) : Spans 2 (third x) := by
  intro P hp hs
  have hb (i : Fin 5) := hs _ (Or.inr ⟨i, rfl⟩)
  refine hr.span.step hr.span_b hp ?_
  rintro _ ⟨r, rfl⟩ _ ⟨i, rfl⟩
  rcases five_cases i r with rfl | rfl | rfl | rfl | rfl
  · exact hp.congr (hr.at_zero r).symm (hb r)
  · exact hp.congr (hr.at_one i).symm (hb i)
  · exact hp.congr (hr.at_two i).symm (hb i)
  · exact hp.congr (hr.at_three i).symm (hs _ (Or.inl rfl))
  · exact hp.congr ((map_one (q 2)).trans (hr.at_four i).symm) hp.one

end Martinet.Circulant
