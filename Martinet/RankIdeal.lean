module

public import Martinet.RankRing
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

@[expose] public section

/-!
# Integral representatives of 2-torsion classes

For a positive integer m, `Rep c m` means that c has an integral representative
whose square is the principal ideal (m). The square-root ideal, if it exists,
is unique. We may discard any rational square factor of m.
-/

open NumberField Algebra
open scoped nonZeroDivisors

namespace Martinet.Rank

section General

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

def Rep (c : ClassGroup R) (m : ℕ) : Prop :=
  ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = c ∧ (I : Ideal R)^2 = Ideal.span {(m : R)}

variable {c c' : ClassGroup R} {m n : ℕ}

lemma mk_principal_iff (I : (Ideal R)⁰) :
    ClassGroup.mk0 I = 1 ↔ ∃ x : R, (I : Ideal R) = Ideal.span {x} := by
  rw [ClassGroup.mk0_eq_one_iff, Submodule.isPrincipal_iff]

lemma mk_mul_principal_iff (I J : (Ideal R)⁰) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = 1 ↔
      ∃ x : R, (I : Ideal R) * (J : Ideal R) = Ideal.span {x} := by
  rw [← map_mul, mk_principal_iff, Submonoid.coe_mul]

lemma ideal_sq_inj {I J : Ideal R} (h : I^2 = J^2) : I = J := by
  apply le_antisymm
  · rw [← Ideal.dvd_iff_le, ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0), h]
  · rw [← Ideal.dvd_iff_le, ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0), h]

lemma Rep.unique (h : Rep c m) (h' : Rep c' m) : c = c' := by
  obtain ⟨I, rfl, hI⟩ := h
  obtain ⟨J, rfl, hJ⟩ := h'
  exact congrArg ClassGroup.mk0 (Subtype.ext (ideal_sq_inj (hI.trans hJ.symm)))

lemma Rep.sq (h : Rep c m) : c^2 = 1 := by
  obtain ⟨I, rfl, hI⟩ := h
  rw [sq, mk_mul_principal_iff]
  exact ⟨m, by rwa [← sq]⟩

lemma Rep.mul (h : Rep c m) (h' : Rep c' n) : Rep (c*c') (m*n) := by
  obtain ⟨I, rfl, hI⟩ := h
  obtain ⟨J, rfl, hJ⟩ := h'
  refine ⟨I*J, map_mul _ _ _, ?_⟩
  rw [Submonoid.coe_mul, mul_pow, hI, hJ, Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]

lemma Rep.strip (h : Rep c (n^2*m)) : Rep c m := by
  obtain ⟨I, rfl, hI⟩ := h
  let P := Ideal.span {(n : R)}
  have hI' : (I : Ideal R)^2 = P^2 * Ideal.span {(m : R)} := by
    rw [hI, Nat.cast_mul, Nat.cast_pow, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow]
  obtain ⟨J,hJ⟩ : P ∣ (I : Ideal R) :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_, hI'⟩
  have hnz : P*J ≠ 0 := hJ ▸ nonZeroDivisors.coe_ne_zero I
  have hP : P ≠ 0 := left_ne_zero_of_mul hnz
  let P' : (Ideal R)⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩
  let J' : (Ideal R)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul hnz)⟩
  refine ⟨J', ?_, ?_⟩
  · have hIF : I = P'*J' := Subtype.ext hJ
    have hP' : ClassGroup.mk0 P' = 1 := (mk_principal_iff P').mpr ⟨n,rfl⟩
    rw [hIF, map_mul, hP', one_mul]
  · rw [hJ, mul_pow] at hI'
    exact mul_left_cancel₀ (pow_ne_zero 2 hP) hI'

omit [IsDedekindDomain R] in
lemma span_natAbs (n : ℤ) :
    Ideal.span {(n.natAbs : R)} = Ideal.span {(n : R)} := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Int.cast_neg, Ideal.span_singleton_neg]

lemma idealNonzero {I : Ideal R} {x : R} (hx : x ≠ 0)
    (hI : I^2 = Ideal.span {x}) : I ∈ (Ideal R)⁰ := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  rw [h, zero_pow (by decide : 2 ≠ 0), Ideal.zero_eq_bot] at hI
  exact hx (Ideal.span_singleton_eq_bot.mp hI.symm)

lemma adjust (I : (Ideal R)⁰) (hc : (ClassGroup.mk0 I)^2 = 1)
    {x y : R} {z : ℤ} (hy : y ≠ 0) (hI : (I : Ideal R)^2 = Ideal.span {x})
    (hyx : y^2 = (z : R)*x) : Rep (ClassGroup.mk0 I) z.natAbs := by
  have h : (Ideal.span {y})^2 = (I : Ideal R)^2 * Ideal.span {(z : R)} := by
    rw [Ideal.span_singleton_pow, hyx, hI, Ideal.span_singleton_mul_span_singleton, mul_comm x]
  obtain ⟨J,hJ⟩ : (I : Ideal R) ∣ Ideal.span {y} :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_, h⟩
  have hn : (I : Ideal R) * J ≠ 0 := by
    rw [← hJ, Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hy
  let J' : (Ideal R)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul hn)⟩
  refine ⟨J', ?_, ?_⟩
  · apply mul_left_cancel (a := ClassGroup.mk0 I)
    rw [← sq, hc, mk_mul_principal_iff]
    exact ⟨y,hJ.symm⟩
  · rw [span_natAbs]
    rw [hJ, mul_pow] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 (nonZeroDivisors.coe_ne_zero I)) h

end General

variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable {c : ClassGroup (𝓞 K)} {m : ℕ}

lemma norm_eq_of_sq {I : Ideal (𝓞 K)} (hI : I^2 = Ideal.span {(m : 𝓞 K)}) :
    Ideal.absNorm I = m := by
  have h := congrArg Ideal.absNorm hI
  rw [map_pow, Ideal.absNorm_span_natCast, IsQuadraticExtension.finrank_eq_two] at h
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h

lemma Rep.pos (h : Rep c m) : 0 < m := by
  obtain ⟨I, -, hI⟩ := h
  rw [← norm_eq_of_sq hI]
  exact Ideal.absNorm_pos_of_nonZeroDivisors I

/-- Descent to a rational integer by the quadratic trace identity. -/
lemma rep_of_sq {t : 𝓞 K} (ht : t^2 = -766227) (hc : c^2 = 1) :
    ∃ m, Rep c m := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective c
  have hc' := hc
  rw [sq, mk_mul_principal_iff] at hc'
  obtain ⟨x,hI⟩ := hc'
  rw [← sq] at hI
  let n := Ideal.absNorm (I : Ideal (𝓞 K))
  have hn : Algebra.norm ℤ x = (n : ℤ)^2 := by
    have h := congrArg Ideal.absNorm hI
    rw [map_pow, Ideal.absNorm_span_singleton] at h
    exact (abs_of_nonneg (norm_nonneg ht x)).symm.trans (by
      rw [← Int.natCast_natAbs, ← h, Nat.cast_pow])
  by_cases h : x + (n : 𝓞 K) = 0
  · refine ⟨n, I, rfl, ?_⟩
    rw [hI, eq_neg_of_add_eq_zero_left h, Ideal.span_singleton_neg]
  · refine ⟨_, adjust I hc (z := Algebra.trace ℤ (𝓞 K) x + 2 * (n : ℤ)) h hI ?_⟩
    have hq := quadratic x
    rw [hn] at hq
    push_cast at hq ⊢
    linear_combination hq

omit [Algebra.IsQuadraticExtension ℚ K] in
lemma rep_dvd {t : 𝓞 K} (ht : t^2 = -766227) (hm : m ∣ 766227) :
    ∃ c : ClassGroup (𝓞 K), Rep c m := by
  obtain ⟨n,hn⟩ := hm
  have hmn : IsCoprime (m : 𝓞 K) (n : 𝓞 K) := by
    have hcop : m.Coprime n := Nat.coprime_of_squarefree_mul (hn ▸ squarefreeD)
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      hcop.isCoprime.map (Int.castRingHom (𝓞 K))
  let M := Ideal.span {(m : 𝓞 K)}
  let N := Ideal.span {(n : 𝓞 K)}
  let T := Ideal.span {t}
  have htop : M ⊔ N = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hmn)
  have hT : T*T = M*N := by
    dsimp [T,M,N]
    rw [← sq, Ideal.span_singleton_pow, ht, Ideal.span_singleton_neg,
      Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hn, Nat.cast_ofNat]
  have hsq : (M ⊔ T)^2 = M := by
    rw [sq, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, hT]
    apply le_antisymm
    · exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
        (sup_le Ideal.mul_le_right Ideal.mul_le_left)
    · calc
        M = M * (M ⊔ N) := by rw [htop, Ideal.mul_top]
        _ = M*M ⊔ M*N := Ideal.mul_sup _ _ _
        _ ≤ _ := sup_le_sup le_sup_left le_sup_right
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : 766227 ≠ 0) ⟨n,hn⟩
  have h0 : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  let I : (Ideal (𝓞 K))⁰ := ⟨M ⊔ T, idealNonzero h0 hsq⟩
  exact ⟨ClassGroup.mk0 I, I, rfl, hsq⟩

/-- A representative of least norm has squarefree norm. -/
lemma squarefree_rep {t : 𝓞 K} (ht : t^2 = -766227) (hc : c^2 = 1) :
    ∃ m, Rep c m ∧ Squarefree m := by
  classical
  have he := rep_of_sq ht hc
  let m := Nat.find he
  have hm : Rep c m := Nat.find_spec he
  refine ⟨m,hm, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  rintro p hp ⟨d,hd⟩
  rw [← sq] at hd
  have hd' : Rep c d := Rep.strip (hd ▸ hm)
  have hle : m ≤ d := Nat.find_min' he hd'
  have hp' : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  have hlt : d < m := by
    rw [hd]
    exact lt_mul_of_one_lt_left hd'.pos hp'
  exact (not_lt_of_ge hle) hlt

/-- Every prime factor of a squarefree representative must divide the discriminant. -/
lemma Rep.support {w : 𝓞 K} (hw : (2*w-1)^2 = -766227)
    (h : Rep c m) (hsq : Squarefree m) : m ∣ 766227 := by
  have hm : m ≠ 0 := h.pos.ne'
  obtain ⟨I, -, hI⟩ := h
  refine Nat.dvd_of_primeFactorsList_subperm hm
    (List.subperm_of_subset ((Nat.squarefree_iff_nodup_primeFactorsList hm).mp hsq) ?_)
  intro p hp
  obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList hm).mp hp
  apply (Nat.mem_primeFactorsList (by decide : 766227 ≠ 0)).mpr
  refine ⟨hp',?_⟩
  by_contra hn
  have hle : (I : Ideal (𝓞 K)) ≤ Ideal.span {(p : 𝓞 K)} := by
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    apply dvd_of_dvd_sq hw hp' hn
    have hx' := Ideal.pow_mem_pow hx 2
    rw [hI, Ideal.mem_span_singleton] at hx'
    obtain ⟨n,hn'⟩ := hd
    exact dvd_trans ⟨(n : 𝓞 K), by rw [hn',Nat.cast_mul]⟩ hx'
  have hnm := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast, IsQuadraticExtension.finrank_eq_two,
    norm_eq_of_sq hI, _root_.sq] at hnm
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp' hnm

omit [Algebra.IsQuadraticExtension ℚ K] in
lemma rep_all {t : 𝓞 K} (ht : t^2 = -766227) :
    Rep (1 : ClassGroup (𝓞 K)) 766227 := by
  let T := Ideal.span {t}
  have hT : T^2 = Ideal.span {((766227 : ℕ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_pow, ht, Ideal.span_singleton_neg, Nat.cast_ofNat]
  let I : (Ideal (𝓞 K))⁰ := ⟨T,idealNonzero (by norm_num : ((766227 : ℕ) : 𝓞 K) ≠ 0) hT⟩
  exact ⟨I, (mk_principal_iff I).mpr ⟨t,rfl⟩, hT⟩

/-- The product of all five ramified primes is principal. This permits choosing a
divisor of 7161, omitting the prime 107. -/
lemma rep_small {w : 𝓞 K} (hw : (2*w-1)^2 = -766227) (hc : c^2 = 1) :
    ∃ m, m ∣ 7161 ∧ Rep c m := by
  obtain ⟨m,hm,hs⟩ := squarefree_rep hw hc
  have hd := hm.support hw hs
  by_cases hp : 107 ∣ m
  · obtain ⟨n,hn⟩ := hd
    have hsmall : n ∣ 7161 := by
      obtain ⟨k,hk⟩ := hp
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 107)
      rw [show 107 * 7161 = 766227 by decide, hn, hk]
      ring
    have hprod := hm.mul (rep_all hw)
    rw [mul_one, hn, ← mul_assoc, ← sq] at hprod
    exact ⟨n,hsmall,hprod.strip⟩
  · have hcop := ((by decide : Nat.Prime 107).coprime_iff_not_dvd.mpr hp).symm
    rw [show 766227 = 107 * 7161 by decide] at hd
    exact ⟨m,hcop.dvd_of_dvd_mul_left hd,hm⟩

lemma small_principal {t : 𝓞 K} (ht : t^2 = -766227) (hm : m ∣ 7161)
    (h : Rep (1 : ClassGroup (𝓞 K)) m) : m = 1 := by
  have hsf : Squarefree m := squarefreeD.squarefree_of_dvd (hm.trans (by decide))
  have hle : m ≤ 7161 := Nat.le_of_dvd (by decide) hm
  obtain ⟨I,hI,hI'⟩ := h
  obtain ⟨x,hx⟩ := (mk_principal_iff I).mp hI
  have hnorm := norm_eq_of_sq hI'
  rw [hx,Ideal.absNorm_span_singleton] at hnorm
  have hn : Algebra.norm ℤ x = m := by
    rw [← hnorm, Int.natCast_natAbs, abs_of_nonneg (norm_nonneg ht x)]
  obtain ⟨a,ha⟩ := small_norm_square ht x (by rw [hn]; exact_mod_cast hle)
  have he : m = a.natAbs * a.natAbs := by
    rw [← hnorm,ha,sq,Int.natAbs_mul]
  have ha1 := Nat.isUnit_iff.mp (hsf _ (dvd_of_eq he.symm))
  rw [he, ha1, one_mul]

lemma small_unique {t : 𝓞 K} (ht : t^2 = -766227) {n : ℕ}
    (hm : m ∣ 7161) (hn : n ∣ 7161) (h : Rep c m) (h' : Rep c n) : m = n := by
  have hgl : m.gcd n ∣ m.lcm n := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left _ _)
  obtain ⟨d,hd⟩ := hgl
  have hd' : d ∣ 7161 := dvd_trans (show d ∣ m.lcm n from ⟨m.gcd n, hd.trans (mul_comm _ _)⟩)
    (Nat.lcm_dvd hm hn)
  have hprod := h.mul h'
  rw [← sq, h.sq, ← Nat.gcd_mul_lcm, hd, ← mul_assoc, ← sq] at hprod
  have hd1 := small_principal ht hd' hprod.strip
  rw [hd1,mul_one] at hd
  apply Nat.dvd_antisymm
  · exact (Nat.dvd_lcm_left m n).trans (by rw [hd]; exact Nat.gcd_dvd_right m n)
  · exact (Nat.dvd_lcm_right m n).trans (by rw [hd]; exact Nat.gcd_dvd_left m n)

end Martinet.Rank
