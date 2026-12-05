module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Explicit sumset sizes
   in additive number theory", arXiv:2505.05329, https://arxiv.org/abs/2505.05329, DOI:
   https://doi.org/10.4153/S0008439525101549. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Papers.arxiv_2505_05329.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Section 1 Background Theorems on Sumset Sizes (`arXiv:2505.05329`)

Formalization of all Section 1 background theorems and concrete computations from Melvyn B.
Nathanson's *Explicit sumset sizes in additive number theory* (`arXiv:2505.05329`), proved
unconditionally under standard Lean axioms.

## Main declarations

* Higher-dimensional invariance: `sumsetSizeSet_fin_int_eq`.
* $2$-fold sumset sizes and realizing bound: `theorem_calc_two_k`,
  `theorem_calc_two_k_witness`, `minRealizingBound_two_lt`.
* Exponential bound on $N(h, k)$: `minRealizingBound_le_pow`, `theorem_minRealizingBound_lt`.
* Concrete $h = k = 3$ examples: `three_sumset_012`, `three_sumset_013`, `three_sumset_014`,
  `sumsetSizeSet_three_three`.
* Missing sizes and Schinina's gap theorem: `theorem_calc_h_k`, `sumsetSizeSet_ne_Icc`,
  `theorem_schinina`.
* Classification of $3$-element sumset sizes: `theorem_h_three`.

## Source correspondence

Corresponds to Section 1 (L241–393) of `Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329`): L241–242 ($\mathbb{Z}^n$ invariance), L277–295 (Theorem 1 and
$N(2, k) < 2^k$), L298–303 (Theorem 2), L328–342 ($h = k = 3$ examples), L349–355 (Theorem 3),
L369–378 (Theorem 4), and L383–388 (Theorem 5).
-/

public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2505_05329

/-! ### 1. Higher-dimensional invariance -/

private lemma nsmul_image_addMonoidHom {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (h : ℕ) (A : Finset G) :
    h • A.image f = (h • A).image f := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, ih]; ext x; simp only [Finset.mem_add, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩ ↦
        ⟨u + v, ⟨u, hu, v, hv, rfl⟩, (map_add f u v).trans hEq⟩,
      fun ⟨_, ⟨u, hu, v, hv, rfl⟩, hEq⟩ ↦
        ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, (map_add f u v).symm.trans hEq⟩⟩

private lemma nsmul_image_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (m : G) (h : ℕ) (A : Finset G) :
    h • A.image (· - m) = (h • A).image (· - h • m) := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero]
  | succ r ih =>
    rw [succ_nsmul (A.image (· - m)) r, succ_nsmul A r, ih]
    ext x; simp only [Finset.mem_add, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hEq⟩ ↦
        ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [← hEq, succ_nsmul m r]; abel⟩,
      fun ⟨_, ⟨u, hu, v, hv, rfl⟩, hEq⟩ ↦
        ⟨u - r • m, ⟨u, hu, rfl⟩, v - m, ⟨v, hv, rfl⟩, by rw [← hEq, succ_nsmul m r]; abel⟩⟩

private lemma sum_pow_base_inj' {b n : ℕ} (hb : 2 ≤ b) {x y : Fin n → ℕ}
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (heq : ∑ i : Fin n, x i * b ^ (i : ℕ) = ∑ i : Fin n, y i * b ^ (i : ℕ)) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim x y
  | succ m ih =>
    have hsplit : ∀ f : Fin (m + 1) → ℕ, ∑ i : Fin (m + 1), f i * b ^ (i : ℕ) =
        f 0 + b * ∑ i : Fin m, f i.succ * b ^ (i : ℕ) := fun f ↦ by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ, pow_succ]; ring
    rw [hsplit x, hsplit y] at heq
    have h0 : x 0 = y 0 := by
      have hmod := congrArg (· % b) heq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at hmod
    have htail := ih (fun i ↦ hx i.succ) (fun i ↦ hy i.succ)
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega))
    funext i; cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

private lemma nsmul_coord_bounds {n M : ℕ} {A : Finset (Fin n → ℤ)}
    (hA : ∀ v ∈ A, ∀ i : Fin n, 0 ≤ v i ∧ v i ≤ (M : ℤ)) :
    ∀ r : ℕ, ∀ w ∈ r • A, ∀ i : Fin n, 0 ≤ w i ∧ w i ≤ ((r * M : ℕ) : ℤ) := by
  intro r; induction r with
  | zero => intro w hw i; rw [zero_nsmul, Finset.mem_zero] at hw; subst hw; simp
  | succ m ih =>
    intro w hw i
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (succ_nsmul A m ▸ hw)
    have := ih u hu i; have := hA v hv i
    change 0 ≤ u i + v i ∧ u i + v i ≤ (((m + 1) * M : ℕ) : ℤ)
    rw [Nat.add_mul, one_mul, Nat.cast_add]; omega

/-- The set of $h$-fold sumset sizes of $k$-element subsets of $\mathbb{Z}^n$ equals
$\mathcal{R}_{\mathbb{Z}}(h, k)$ for every positive integer $n$. -/
theorem sumsetSizeSet_fin_int_eq {n : ℕ} (hn : 1 ≤ n) (h : ℕ+) (k : ℕ) :
    Finset.sumsetSizeSet (Fin n → ℤ) h k = Finset.sumsetSizeSet ℤ h k := by
  ext t; simp only [Finset.mem_sumsetSizeSet_iff, Finset.pnatSumset_eq_nsmul]
  constructor
  · rintro ⟨A, hAcard, hAsum⟩
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · refine ⟨∅, by simpa using hAcard, ?_⟩
      rw [Finset.nsmul_empty h.ne_zero, Finset.card_empty] at hAsum ⊢; exact hAsum
    · let m : Fin n → ℤ := fun i ↦ (A.image (· i)).min' (hAne.image _)
      let A₁ : Finset (Fin n → ℤ) := A.image (· - m)
      let M : ℕ := A₁.sup fun v ↦ Finset.univ.sup fun i : Fin n ↦ (v i).toNat
      have hA₁_bounds : ∀ v ∈ A₁, ∀ i : Fin n, 0 ≤ v i ∧ v i ≤ (M : ℤ) := fun v hv i ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        have hmin : m i ≤ a i := Finset.min'_le _ _ (Finset.mem_image_of_mem (· i) ha)
        have h0 : 0 ≤ (a - m) i := by change 0 ≤ a i - m i; omega
        have h1 : ((a - m) i).toNat ≤ Finset.univ.sup fun j : Fin n ↦ ((a - m) j).toNat :=
          Finset.le_sup (f := fun j : Fin n ↦ ((a - m) j).toNat) (Finset.mem_univ i)
        have h2 : (Finset.univ.sup fun j : Fin n ↦ ((a - m) j).toNat) ≤ M :=
          Finset.le_sup (f := fun w ↦ Finset.univ.sup fun j : Fin n ↦ (w j).toNat) hv
        omega
      let B : ℕ := (h : ℕ) * M + 2
      let φ : (Fin n → ℤ) →+ ℤ :=
        { toFun := fun v ↦ ∑ i : Fin n, v i * (B : ℤ) ^ (i : ℕ)
          map_zero' := by simp
          map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib] }
      have hφ_injOn : ∀ {S : Finset (Fin n → ℤ)},
          (∀ w ∈ S, ∀ i : Fin n, 0 ≤ w i ∧ w i < (B : ℤ)) →
          Set.InjOn φ (S : Set (Fin n → ℤ)) := fun {S} hS w₁ hw₁ w₂ hw₂ hEq ↦ by
        have h1 := hS w₁ (Finset.mem_coe.mp hw₁); have h2 := hS w₂ (Finset.mem_coe.mp hw₂)
        have hcast : ∀ w : Fin n → ℤ, (∀ i, 0 ≤ w i) →
            ((∑ i : Fin n, (w i).toNat * B ^ (i : ℕ) : ℕ) : ℤ) = φ w := fun w hw ↦ by
          simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_sum, Nat.cast_mul,
            Nat.cast_pow]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Int.toNat_of_nonneg (hw i)]
        have hnat : ∑ i : Fin n, (w₁ i).toNat * B ^ (i : ℕ) =
            ∑ i : Fin n, (w₂ i).toNat * B ^ (i : ℕ) := by
          exact_mod_cast (hcast w₁ fun i ↦ (h1 i).1).trans
            (hEq.trans (hcast w₂ fun i ↦ (h2 i).1).symm)
        have htoNat := sum_pow_base_inj' (by omega : 2 ≤ B)
          (fun i ↦ by have := h1 i; omega) (fun i ↦ by have := h2 i; omega) hnat
        funext i; have := congrFun htoNat i; have := h1 i; have := h2 i; omega
      refine ⟨A₁.image φ, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn (hφ_injOn fun v hv i ↦ by
            have := hA₁_bounds v hv i; have := Nat.le_mul_of_pos_left M h.pos; omega),
          Finset.card_image_of_injective A (fun _ _ hEq ↦ sub_left_inj.mp hEq), hAcard]
      · rw [nsmul_image_addMonoidHom φ (h : ℕ) A₁,
          Finset.card_image_of_injOn (hφ_injOn fun w hw i ↦ by
            have := nsmul_coord_bounds hA₁_bounds (h : ℕ) w hw i; omega),
          nsmul_image_sub, Finset.card_image_of_injective _ (fun _ _ hEq ↦ sub_left_inj.mp hEq),
          hAsum]
  · rintro ⟨A, hAcard, hAsum⟩
    let ι : ℤ →+ (Fin n → ℤ) :=
      { toFun := fun a i ↦ if i = ⟨0, hn⟩ then a else 0
        map_zero' := by ext i; simp
        map_add' := fun a b ↦ by ext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi] }
    have hι_inj : Function.Injective ι := fun a b hEq ↦ by simpa [ι] using congrFun hEq ⟨0, hn⟩
    refine ⟨A.image ι, by rw [Finset.card_image_of_injective A hι_inj, hAcard], ?_⟩
    rw [nsmul_image_addMonoidHom ι (h : ℕ) A, Finset.card_image_of_injective _ hι_inj, hAsum]

/-! ### 2. Exact $2$-fold sumset sizes and realizing bound $N(2, k) < 2^k$ -/

/-- Exact characterization of the $2$-fold sumset size set:
$\mathcal{R}_{\mathbb{Z}}(2, k) = [2k - 1, \binom{k + 1}{2}]$ for all $k \ge 1$. -/
theorem theorem_calc_two_k {k : ℕ} (hk : 1 ≤ k) :
    Finset.sumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) (Nat.choose (k + 1) 2) := by
  rw [Finset.two_sumsetSizeSet_int_eq hk, Nat.choose_two_right, Nat.add_sub_cancel,
    mul_comm (k + 1) k]

/-- Every $2$-fold sumset size $t \in \mathcal{R}_{\mathbb{Z}}(2, k)$ is realized by a $k$-element
subset $A \subseteq [0, 2^k - 1]$. -/
theorem theorem_calc_two_k_witness {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ∈ Finset.sumsetSizeSet ℤ 2 k) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 ((2 : ℤ) ^ k - 1) ∧ A.card = k ∧
      (Finset.pnatSumset 2 A).card = t := by
  rw [Finset.two_sumsetSizeSet_int_eq hk] at ht
  obtain ⟨A, hAsub, hAcard, hAsum⟩ := Finset.exists_two_sumset_card_eq_subset_Icc hk ht
  exact ⟨A, hAsub, hAcard, by rw [Finset.pnatSumset_eq_nsmul]; exact hAsum⟩

/-- The minimal realizing bound for $2$-fold sumsets satisfies $N(2, k) < 2^k$ ($k \ge 1$). -/
theorem minRealizingBound_two_lt {k : ℕ} (hk : 1 ≤ k) : minRealizingBound 2 k < 2 ^ k := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : minRealizingBound 2 k ≤ 2 ^ k - 1 := by
    refine minRealizingBound_le (isRealizingBound_iff.mpr fun t ht ↦ ?_)
    obtain ⟨A, hAsub, hAcard, hAsum⟩ := theorem_calc_two_k_witness hk ht
    refine ⟨A, ?_, hAcard, hAsum⟩
    have hcast : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rwa [hcast]
  omega

/-! ### 3. Exponential upper bound on $N(h, k)$ via vertex solutions and Cramer's rule -/

private lemma card_image_eq_of_eq_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (hfg : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (S.image f).card = (S.image g).card := by
  classical
  refine Finset.card_bij (fun z hz ↦ g (Finset.mem_image.mp hz).choose)
    (fun z hz ↦ Finset.mem_image_of_mem g (Finset.mem_image.mp hz).choose_spec.1)
    (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      have h1 := (Finset.mem_image.mp hz₁).choose_spec
      have h2 := (Finset.mem_image.mp hz₂).choose_spec
      rw [← h1.2, ← h2.2]; exact (hfg _ h1.1 _ h2.1).mpr hEq)
    (fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      have h1 := (Finset.mem_image.mp (Finset.mem_image_of_mem f hx)).choose_spec
      exact ⟨f x, Finset.mem_image_of_mem f hx, (hfg _ h1.1 _ hx).mp h1.2⟩)

private lemma exists_vertex_int_solution {d : ℕ} {B : ℤ} (E P : Finset (Fin d → ℤ))
    (hEP_l1 : ∀ c ∈ E ∪ P, ∑ j : Fin d, |c j| ≤ B)
    (hsingle : ∀ j : Fin d, Pi.single j (1 : ℤ) ∈ P)
    (hfeas : ∃ v : Fin d → ℤ,
      (∀ c ∈ E, ∑ j : Fin d, c j * v j = 0) ∧ (∀ c ∈ P, (1 : ℤ) ≤ ∑ j : Fin d, c j * v j)) :
    ∃ w : Fin d → ℤ,
      (∀ c ∈ E, ∑ j : Fin d, c j * w j = 0) ∧
      (∀ c ∈ P, (1 : ℤ) ≤ ∑ j : Fin d, c j * w j) ∧
      (∀ j : Fin d, |w j| ≤ (B + 1) ^ d) := by
  classical
  obtain ⟨v, hvE, hvP⟩ := hfeas
  let castQ : (Fin d → ℤ) → (Fin d → ℚ) := fun c j ↦ (c j : ℚ)
  let qdot : (Fin d → ℤ) → (Fin d → ℚ) → ℚ := fun c u ↦ ∑ j : Fin d, (c j : ℚ) * u j
  let K : Set (Fin d → ℚ) := {u | (∀ c ∈ E, qdot c u = 0) ∧ (∀ c ∈ P, 1 ≤ qdot c u)}
  have hcast_dot : ∀ (c w : Fin d → ℤ), qdot c (castQ w) = ((∑ j, c j * w j : ℤ) : ℚ) :=
    fun c w ↦ by simp [qdot, castQ]
  have hvK : castQ v ∈ K := ⟨fun c hc ↦ by rw [hcast_dot, hvE c hc, Int.cast_zero],
    fun c hc ↦ by rw [hcast_dot]; exact_mod_cast hvP c hc⟩
  let T : (Fin d → ℚ) → Finset (Fin d → ℤ) := fun u ↦ E ∪ P.filter fun c ↦ qdot c u = 1
  let rk : (Fin d → ℚ) → ℕ :=
    fun u ↦ Module.finrank ℚ (Submodule.span ℚ (castQ '' (T u : Set (Fin d → ℤ))))
  have hrk_le : ∀ u, rk u ≤ d := fun u ↦
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ)
  let Rset : Finset ℕ := (Finset.range (d + 1)).filter fun r ↦ ∃ u ∈ K, rk u = r
  have hRset_ne : Rset.Nonempty := ⟨rk (castQ v), Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le _)), castQ v, hvK, rfl⟩⟩
  obtain ⟨u, huK, hu_rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem Rset hRset_ne)).2
  have hu_max : ∀ u' ∈ K, rk u' ≤ rk u := fun u' hu'K ↦ hu_rk ▸ Finset.le_max' Rset (rk u')
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le u')), u', hu'K, rfl⟩)
  have hrk_eq_d : rk u = d := by
    by_contra hne
    have hlt : rk u < d := Nat.lt_of_le_of_ne (hrk_le u) hne
    let W : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ (castQ '' (T u : Set (Fin d → ℤ)))
    let Ψ : (Fin d → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
      { toFun := fun z ↦
          { toFun := fun w ↦ ∑ j : Fin d, w.1 j * z j
            map_add' := fun w₁ w₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r w ↦ by simp [SetLike.val_smul, mul_assoc, ← Finset.mul_sum] }
        map_add' := fun z₁ z₂ ↦ by ext w; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by
          ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    have hrange_le : Module.finrank ℚ (LinearMap.range Ψ) ≤ rk u :=
      (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_fin_fun] at hrn
    have hker_ne : LinearMap.ker Ψ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hrn; omega
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ : ∃ z₀ ∈ LinearMap.ker Ψ, z₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hker_ne ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, z₀ j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz₀_ne (funext hall)
    let z : Fin d → ℚ := if z₀ j₀ < 0 then z₀ else -z₀
    have hz_j₀ : z j₀ < 0 := by
      dsimp [z]; split_ifs with hneg
      · exact hneg
      · exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hj₀))
    have hz_orth : ∀ w ∈ W, ∑ j : Fin d, w j * z j = 0 := fun w hw ↦ by
      have h0 : ∑ j : Fin d, w j * z₀ j = 0 := by
        simpa [Ψ] using
          congrArg (fun f : Module.Dual ℚ W ↦ f ⟨w, hw⟩) (LinearMap.mem_ker.mp hz₀_mem)
      dsimp [z]; split_ifs; exacts [h0, by simp [mul_neg, Finset.sum_neg_distrib, h0]]
    have hz_T : ∀ c ∈ T u, qdot c z = 0 := fun c hc ↦
      hz_orth (castQ c) (Submodule.subset_span ⟨c, hc, rfl⟩)
    let S : Finset (Fin d → ℤ) := (P \ T u).filter fun c ↦ qdot c z < 0
    have hS_ne : S.Nonempty := by
      have hval : qdot (Pi.single j₀ (1 : ℤ)) z = z j₀ := by simp [qdot, Pi.single_apply]
      exact ⟨Pi.single j₀ 1, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨hsingle j₀, fun hmem ↦ by linarith [hz_T _ hmem]⟩, by linarith⟩⟩
    let step : (Fin d → ℤ) → ℚ := fun c ↦ (qdot c u - 1) / (-qdot c z)
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := Finset.exists_min_image S step hS_ne
    have hc₀P : c₀ ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₀_mem).1).1
    have hc₀notT : c₀ ∉ T u := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₀_mem).1).2
    have hc₀z : qdot c₀ z < 0 := (Finset.mem_filter.mp hc₀_mem).2
    let t₀ : ℚ := step c₀
    have ht₀_pos : 0 < t₀ := div_pos (by
      have hne1 : qdot c₀ u ≠ 1 := fun h1 ↦
        hc₀notT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc₀P, h1⟩))
      linarith [lt_of_le_of_ne (huK.2 c₀ hc₀P) (Ne.symm hne1)]) (by linarith)
    let u' : Fin d → ℚ := u + t₀ • z
    have hqdot_u' : ∀ c, qdot c u' = qdot c u + t₀ * qdot c z := fun c ↦ by
      simp only [qdot, u', Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hu'K : u' ∈ K := ⟨
      fun c hcE ↦ by rw [hqdot_u', huK.1 c hcE, hz_T c (Finset.mem_union_left _ hcE)]; ring,
      fun c hcP ↦ by
        rw [hqdot_u']
        by_cases hcz : qdot c z < 0
        · have hcS : c ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hcP, fun hm ↦ by linarith [hz_T c hm]⟩, hcz⟩
          linarith [(le_div_iff₀ (by linarith : 0 < -qdot c z)).mp (hc₀_min c hcS)]
        · linarith [huK.2 c hcP, mul_nonneg (le_of_lt ht₀_pos) (not_lt.mp hcz)]⟩
    have hT_sub : T u ⊆ T u' := fun c hc ↦ (Finset.mem_union.mp hc).elim (Finset.mem_union_left _)
      fun hcF ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcF).1,
        by rw [hqdot_u', (Finset.mem_filter.mp hcF).2, hz_T c hc]; ring⟩)
    have hc₀_T' : c₀ ∈ T u' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc₀P, by
      rw [hqdot_u']; dsimp [t₀, step]; have : qdot c₀ z ≠ 0 := ne_of_lt hc₀z; field_simp; ring⟩)
    have hW_lt : W < Submodule.span ℚ (castQ '' (T u' : Set (Fin d → ℤ))) :=
      lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hT_sub)))
        fun hEq ↦ by linarith [hz_orth (castQ c₀) (hEq ▸ Submodule.subset_span ⟨c₀, hc₀_T', rfl⟩)]
    exact absurd (hu_max u' hu'K) (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hW_lt))
  obtain ⟨bset, hbset_sub, hbset_span, hbset_li⟩ :=
    exists_linearIndependent ℚ (castQ '' (T u : Set (Fin d → ℤ)))
  have htop := Submodule.eq_top_of_finrank_eq (hrk_eq_d.trans (Module.finrank_fin_fun ℚ).symm)
  rw [htop] at hbset_span
  have : Fintype bset := (((T u).finite_toSet.image castQ).subset hbset_sub).fintype
  let Bas : Module.Basis bset ℚ (Fin d → ℚ) := Module.Basis.mk hbset_li (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbset_span])
  have hcard_b : Fintype.card bset = d := by
    rw [← Module.finrank_eq_card_basis Bas, Module.finrank_fin_fun]
  let eb : Fin d ≃ bset := (Fintype.equivFinOfCardEq hcard_b).symm
  choose r hr_mem hr_eq using fun i : Fin d ↦ hbset_sub (eb i).2
  have hli_r : LinearIndependent ℚ (fun i : Fin d ↦ castQ (r i)) := by
    have : (fun i : Fin d ↦ castQ (r i)) = ((↑) : bset → Fin d → ℚ) ∘ eb := funext hr_eq
    rw [this]; exact hbset_li.comp eb eb.injective
  let M : Matrix (Fin d) (Fin d) ℤ := fun i j ↦ r i j
  let MQ : Matrix (Fin d) (Fin d) ℚ := (Int.castRingHom ℚ).mapMatrix M
  have hdet_cast : (M.det : ℚ) = MQ.det := (Int.castRingHom ℚ).map_det M
  have hM_det_ne : M.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀, hv₀_ne, hv₀_eq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
      (hdet_cast ▸ h0.symm ▸ Int.cast_zero : MQ.det = 0)
    have hMQ_ij : ∀ i j, MQ i j = (r i j : ℚ) := fun _ _ ↦ rfl
    have hsum0 : ∑ i : Fin d, v₀ i • castQ (r i) = 0 := funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct, hMQ_ij, castQ] using congrFun hv₀_eq j
    exact hv₀_ne (funext (Fintype.linearIndependent_iff.mp hli_r v₀ hsum0))
  let e : Fin d → ℤ := fun i ↦ if r i ∈ E then 0 else 1
  let w' : Fin d → ℤ := M.cramer e
  have hMQ_u : MQ *ᵥ u = castQ e := funext fun i ↦ by
    change qdot (r i) u = (e i : ℚ); dsimp [e]; split_ifs with hE
    · rw [huK.1 (r i) hE, Int.cast_zero]
    · rcases Finset.mem_union.mp (hr_mem i) with hE' | hF
      · exact absurd hE' hE
      · rw [(Finset.mem_filter.mp hF).2, Int.cast_one]
  have hw'_adj : castQ w' = MQ.adjugate *ᵥ castQ e := funext fun j ↦ by
    simp only [castQ, w', Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by
      simpa [MQ] using congrArg (· * (e l : ℚ))
        (congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate M) j) l)
  have hw'_eq : castQ w' = (M.det : ℚ) • u := calc
    castQ w' = MQ.adjugate *ᵥ (MQ *ᵥ u) := by rw [hw'_adj, hMQ_u]
    _ = (MQ.det • (1 : Matrix (Fin d) (Fin d) ℚ)) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    _ = (M.det : ℚ) • u := by rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← hdet_cast]
  let w : Fin d → ℤ := if 0 < M.det then w' else -w'
  have hw_eq : castQ w = ((|M.det| : ℤ) : ℚ) • u := funext fun j ↦ by
    dsimp [w, castQ]; split_ifs with hpos
    · rw [abs_of_pos hpos]; exact congrFun hw'_eq j
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hM_det_ne), Pi.neg_apply, Int.cast_neg,
        Int.cast_neg, neg_mul]
      simpa [castQ] using congrArg Neg.neg (congrFun hw'_eq j)
  have hqdot_w : ∀ c, ((∑ j : Fin d, c j * w j : ℤ) : ℚ) = ((|M.det| : ℤ) : ℚ) * qdot c u :=
    fun c ↦ by
      rw [← hcast_dot, hw_eq]; simp only [qdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨w,
    fun c hcE ↦ by
      have h0 : ((∑ j : Fin d, c j * w j : ℤ) : ℚ) = 0 :=
        (hqdot_w c).trans (by rw [huK.1 c hcE, mul_zero])
      exact_mod_cast h0,
    fun c hcP ↦ by
      have hdet1 : (1 : ℤ) ≤ |M.det| := by have := abs_pos.mpr hM_det_ne; omega
      have h1 : (1 : ℚ) ≤ ((∑ j : Fin d, c j * w j : ℤ) : ℚ) := by
        rw [hqdot_w c]
        calc (1 : ℚ) ≤ ((|M.det| : ℤ) : ℚ) * 1 := by rw [mul_one]; exact_mod_cast hdet1
          _ ≤ ((|M.det| : ℤ) : ℚ) * qdot c u :=
              mul_le_mul_of_nonneg_left (huK.2 c hcP) (by exact_mod_cast abs_nonneg M.det)
      exact_mod_cast h1,
    fun j ↦ ?_⟩
  rw [show |w j| = |(M.updateCol j e).det| by
    rw [← Matrix.cramer_apply]; dsimp [w]; split_ifs <;> simp [w']]
  calc |(M.updateCol j e).det|
      ≤ ∏ i : Fin d, ∑ l : Fin d, |(M.updateCol j e) i l| :=
        Matrix.abs_det_le_prod_sum_abs (M.updateCol j e)
    _ ≤ ∏ _i : Fin d, (B + 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun l _ ↦ abs_nonneg _) fun i _ ↦ by
          have hri : r i ∈ E ∪ P := (Finset.mem_union.mp (hr_mem i)).elim
            (Finset.mem_union_left _)
            fun hF ↦ Finset.mem_union_right _ (Finset.mem_filter.mp hF).1
          calc ∑ l : Fin d, |(M.updateCol j e) i l|
              ≤ ∑ l : Fin d, (|r i l| + if l = j then |e i| else 0) :=
                Finset.sum_le_sum fun l _ ↦ by
                  by_cases hlj : l = j
                  · subst hlj; simp only [Matrix.updateCol_self, ↓reduceIte]
                    linarith [abs_nonneg (r i l)]
                  · simp [Matrix.updateCol, Function.update, hlj, M]
            _ = (∑ l : Fin d, |r i l|) + |e i| := by
                rw [Finset.sum_add_distrib,
                  Finset.sum_ite_eq' Finset.univ j (fun _ ↦ |e i|)]; simp
            _ ≤ B + 1 := by
                have : |e i| ≤ 1 := by dsimp [e]; split_ifs <;> norm_num
                linarith [hEP_l1 (r i) hri]
    _ = (B + 1) ^ d := by simp

/-- Exponential realizing bound $N(h, k) \le (2h + 1)^{k - 1}$ for all $h \ge 1$ and $k \ge 2$. -/
theorem minRealizingBound_le_pow {h : ℕ+} {k : ℕ} (hk : 2 ≤ k) :
    minRealizingBound h k ≤ (2 * (h : ℕ) + 1) ^ (k - 1) := by
  classical
  refine minRealizingBound_le (isRealizingBound_iff.mpr fun t ht ↦ ?_)
  obtain ⟨A, hAcard, hAsum⟩ := Finset.mem_sumsetSizeSet_iff.mp ht
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := A.min' hAne; let A₀ : Finset ℤ := affineImage 1 (-m) A
  obtain ⟨d, hd_eq⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hA₀_card' : A₀.card = d + 1 :=
    (card_affineImage one_ne_zero (-m) A).trans (hAcard.trans hd_eq)
  have hA₀_nonneg : ∀ x ∈ A₀, 0 ≤ x := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_affineImage.mp hx; have := Finset.min'_le A a ha; omega
  let emb : Fin (d + 1) ↪o ℤ := A₀.orderEmbOfFin hA₀_card'; let a : Fin (d + 1) → ℤ := emb
  have ha_img : Finset.univ.image a = A₀ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem A₀ hA₀_card' i,
      fun hx ↦ by have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
                  exact this⟩
  have ha0 : a 0 = 0 := by
    have h0mem : (0 : ℤ) ∈ A₀ := mem_affineImage.mpr ⟨m, Finset.min'_mem A hAne, by ring⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (ha_img.symm ▸ h0mem)
    have hge : 0 ≤ a 0 := hA₀_nonneg _ (ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ 0))
    have hle : a 0 ≤ a i := emb.strictMono.monotone (Fin.zero_le i); omega
  let tail : (Fin (d + 1) → ℕ) → (Fin d → ℤ) := fun x j ↦ (x j.succ : ℤ)
  have hdot_tail : ∀ (x : Fin (d + 1) → ℕ) (f : Fin (d + 1) → ℤ), f 0 = 0 →
      dotProd x f = ∑ j : Fin d, tail x j * f j.succ := fun x f hf0 ↦ by
    rw [dotProd_def, Fin.sum_univ_succ, hf0, mul_zero, zero_add]
  let pairs := simplex (h : ℕ) (d + 1) ×ˢ simplex (h : ℕ) (d + 1)
  let E : Finset (Fin d → ℤ) :=
    (pairs.filter fun p ↦ dotProd p.1 a = dotProd p.2 a).image fun p ↦ tail p.1 - tail p.2
  let P : Finset (Fin d → ℤ) :=
    (pairs.filter fun p ↦ dotProd p.2 a < dotProd p.1 a).image fun p ↦ tail p.1 - tail p.2
  have hmkP : ∀ {x y}, x ∈ simplex (h : ℕ) (d + 1) → y ∈ simplex (h : ℕ) (d + 1) →
      dotProd y a < dotProd x a → tail x - tail y ∈ P := fun {x y} hx hy hlt ↦
    Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩, rfl⟩
  have hEP_l1 : ∀ c ∈ E ∪ P, ∑ j : Fin d, |c j| ≤ 2 * (h : ℤ) := fun c hc ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ simplex (h : ℕ) (d + 1), ∃ y ∈ simplex (h : ℕ) (d + 1),
        tail x - tail y = c := by
      rcases Finset.mem_union.mp hc with hmem | hmem <;>
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
          have hp' := (Finset.mem_filter.mp hp).1
          exact ⟨p.1, (Finset.mem_product.mp hp').1, p.2, (Finset.mem_product.mp hp').2, rfl⟩
    rw [mem_simplex_iff] at hx hy
    have hsum_t : ∀ z : Fin (d + 1) → ℕ, ∑ i, z i = (h : ℕ) →
        ∑ j : Fin d, (z j.succ : ℤ) ≤ (h : ℤ) := fun z hz ↦ by
      have : ∑ j : Fin d, z j.succ ≤ ∑ i : Fin (d + 1), z i := by rw [Fin.sum_univ_succ]; omega
      exact_mod_cast this.trans_eq hz
    calc ∑ j : Fin d, |(tail x - tail y) j|
        ≤ ∑ j : Fin d, ((x j.succ : ℤ) + (y j.succ : ℤ)) := Finset.sum_le_sum fun j _ ↦ by
            change |(x j.succ : ℤ) - (y j.succ : ℤ)| ≤ (x j.succ : ℤ) + (y j.succ : ℤ)
            have := Nat.cast_nonneg (α := ℤ) (x j.succ)
            have := Nat.cast_nonneg (α := ℤ) (y j.succ); rw [abs_le]; constructor <;> omega
      _ = (∑ j : Fin d, (x j.succ : ℤ)) + ∑ j : Fin d, (y j.succ : ℤ) := Finset.sum_add_distrib
      _ ≤ (h : ℤ) + (h : ℤ) := add_le_add (hsum_t x hx) (hsum_t y hy)
      _ = 2 * (h : ℤ) := by ring
  let uVec : Fin d → (Fin (d + 1) → ℕ) :=
    fun j i ↦ if i = 0 then (h : ℕ) - 1 else if i = j.succ then 1 else 0
  let zVec : Fin (d + 1) → ℕ := fun i ↦ if i = 0 then (h : ℕ) else 0
  have hu_mem : ∀ j : Fin d, uVec j ∈ simplex (h : ℕ) (d + 1) := fun j ↦ by
    rw [mem_simplex_iff, Fin.sum_univ_succ]
    simp only [uVec, ↓reduceIte, Fin.succ_ne_zero, Fin.succ_inj]
    rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ 1)]
    have := h.pos; simp only [Finset.mem_univ, ↓reduceIte]; omega
  have hz_mem : zVec ∈ simplex (h : ℕ) (d + 1) := by
    rw [mem_simplex_iff, Fin.sum_univ_succ]; simp [zVec]
  have htail_u : ∀ j : Fin d, tail (uVec j) = Pi.single j (1 : ℤ) := fun j ↦ funext fun l ↦ by
    simp only [tail, uVec, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, Pi.single_apply]
    split_ifs <;> simp
  have htail_z : tail zVec = 0 := funext fun l ↦ by simp [tail, zVec]
  have hsingle_P : ∀ j : Fin d, Pi.single j (1 : ℤ) ∈ P := fun j ↦ by
    simpa [htail_u, htail_z] using hmkP (hu_mem j) hz_mem (by
      rw [hdot_tail _ a ha0, hdot_tail _ a ha0, htail_u, htail_z]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Pi.single_apply, ite_mul,
        one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [emb.strictMono (Fin.succ_pos j), ha0])
  have hdiff_P : ∀ {j₁ j₂ : Fin d}, j₁ < j₂ →
      Pi.single j₂ (1 : ℤ) - Pi.single j₁ (1 : ℤ) ∈ P := fun {j₁ j₂} hlt ↦ by
    simpa [htail_u] using hmkP (hu_mem j₂) (hu_mem j₁) (by
      rw [hdot_tail _ a ha0, hdot_tail _ a ha0, htail_u, htail_u]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; exact emb.strictMono (Fin.succ_lt_succ_iff.mpr hlt))
  obtain ⟨w, hwE, hwP, hw_abs⟩ :=
    exists_vertex_int_solution E P hEP_l1 hsingle_P ⟨fun j ↦ a j.succ,
      fun c hc ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [← hdot_tail p.1 a ha0, ← hdot_tail p.2 a ha0, (Finset.mem_filter.mp hp).2, sub_self],
      fun c hc ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; have := (Finset.mem_filter.mp hp).2
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [← hdot_tail p.1 a ha0, ← hdot_tail p.2 a ha0]; omega⟩
  have hw_pos : ∀ j : Fin d, 0 < w j := fun j ↦ by
    have h1 := hwP _ (hsingle_P j)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h1; omega
  have hw_mono : StrictMono w := fun j₁ j₂ hlt ↦ by
    have h1 := hwP _ (hdiff_P hlt)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1; omega
  let b : Fin (d + 1) → ℤ := Fin.cons 0 w
  have hb_mono : StrictMono b := fun i₁ i₂ hlt ↦ by
    cases i₁ using Fin.cases with
    | zero => cases i₂ using Fin.cases with
      | zero => exact absurd hlt (lt_irrefl _)
      | succ j₂ => simpa [b] using hw_pos j₂
    | succ j₁ => cases i₂ using Fin.cases with
      | zero => exact absurd hlt (Fin.not_lt_zero _)
      | succ j₂ => exact hw_mono (Fin.succ_lt_succ_iff.mp hlt)
  have hdiff_b : ∀ x y : Fin (d + 1) → ℕ,
      dotProd x b - dotProd y b = ∑ j : Fin d, (tail x - tail y) j * w j := fun x y ↦ by
    rw [hdot_tail x b rfl, hdot_tail y b rfl, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [b, sub_mul]
  have hdot_iff : ∀ x ∈ simplex (h : ℕ) (d + 1), ∀ y ∈ simplex (h : ℕ) (d + 1),
      dotProd x b = dotProd y b ↔ dotProd x a = dotProd y a := fun x hx y hy ↦
    ⟨fun hEqb ↦ by_contra fun hnea ↦ (lt_or_gt_of_ne hnea).elim
        (fun hlt ↦ by have h1 := hwP _ (hmkP hy hx hlt); rw [← hdiff_b y x] at h1; omega)
        (fun hgt ↦ by have h1 := hwP _ (hmkP hx hy hgt); rw [← hdiff_b x y] at h1; omega),
      fun hEqa ↦ by
        have h0 := hwE _ (Finset.mem_image.mpr ⟨(x, y),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hEqa⟩, rfl⟩)
        rw [← hdiff_b x y] at h0; omega⟩
  refine ⟨Finset.univ.image b, fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc]
    refine ⟨by have hb0 : b 0 = 0 := rfl; linarith [hb_mono.monotone (Fin.zero_le i)], ?_⟩
    cases i using Fin.cases with
    | zero => exact Nat.cast_nonneg _
    | succ j =>
      have h1 := hw_abs j; rw [abs_of_nonneg (le_of_lt (hw_pos j))] at h1
      simpa [b, show d = k - 1 by omega] using h1
  · rw [Finset.card_image_of_injective _ hb_mono.injective, Finset.card_univ, Fintype.card_fin,
      ← hd_eq]
  · have hA₀_sum : (Finset.pnatSumset h A₀).card = t := by
      rw [card_pnatSumset_affineImage one_ne_zero, hAsum]
    rw [← hA₀_sum, ← ha_img, pnatSumset_eq_image_dotProd, pnatSumset_eq_image_dotProd]
    exact card_image_eq_of_eq_iff _ _ _ hdot_iff

/-- Exponential upper bound $N(h, k) < 4(4h)^{k - 1}$ for all $h \ge 3$ and $k \ge 3$. -/
theorem theorem_minRealizingBound_lt {h : ℕ+} (hh : 3 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    minRealizingBound h k < 4 * (4 * (h : ℕ)) ^ (k - 1) := by
  have h1 := minRealizingBound_le_pow (h := h) (k := k) (by omega)
  have h2 := Nat.pow_le_pow_left (show 2 * (h : ℕ) + 1 ≤ 4 * (h : ℕ) by omega) (k - 1)
  have hpos : 0 < (4 * (h : ℕ)) ^ (k - 1) := Nat.pow_pos (by omega)
  omega

/-! ### 4. Concrete $h = k = 3$ sumset computations -/

private lemma pnatSumset_three (A : Finset ℤ) : Finset.pnatSumset 3 A = (A + A) + A := by
  rw [show (3 : ℕ+) = (2 : ℕ+) + 1 by rfl, Finset.pnatSumset_succ,
    show (2 : ℕ+) = (1 : ℕ+) + 1 by rfl, Finset.pnatSumset_succ, Finset.pnatSumset_one]

/-- Concrete computation: $3\{0, 1, 2\} = [0, 6]$ and $|3\{0, 1, 2\}| = 7$. -/
theorem three_sumset_012 :
    Finset.pnatSumset 3 ({0, 1, 2} : Finset ℤ) = Finset.Icc 0 6 ∧
      (Finset.pnatSumset 3 ({0, 1, 2} : Finset ℤ)).card = 7 := by rw [pnatSumset_three]; decide

/-- Concrete computation: $3\{0, 1, 3\} = [0, 7] \cup \{9\}$ and $|3\{0, 1, 3\}| = 9$. -/
theorem three_sumset_013 :
    Finset.pnatSumset 3 ({0, 1, 3} : Finset ℤ) = Finset.Icc 0 7 ∪ {9} ∧
      (Finset.pnatSumset 3 ({0, 1, 3} : Finset ℤ)).card = 9 := by rw [pnatSumset_three]; decide

/-- Concrete computation: $3\{0, 1, 4\} = [0, 6] \cup \{8, 9, 12\}$ and $|3\{0, 1, 4\}| = 10$. -/
theorem three_sumset_014 :
    Finset.pnatSumset 3 ({0, 1, 4} : Finset ℤ) = Finset.Icc 0 6 ∪ {8, 9, 12} ∧
      (Finset.pnatSumset 3 ({0, 1, 4} : Finset ℤ)).card = 10 := by rw [pnatSumset_three]; decide

/-- Exact sumset size set for $h = k = 3$: $\mathcal{R}_{\mathbb{Z}}(3, 3) = \{7, 9, 10\}$. -/
theorem sumsetSizeSet_three_three : Finset.sumsetSizeSet ℤ 3 3 = {7, 9, 10} := by
  rw [Finset.three_sumsetSizeSet_int_three]; ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, Set.mem_insert_iff]; omega

/-! ### 5. Missing sumset sizes and Schinina's gap theorem -/

/-- For all $h \ge 3$ and $k \ge 3$, $hk - h + 2 \notin \mathcal{R}_{\mathbb{Z}}(h, k)$. -/
theorem theorem_calc_h_k {h : ℕ+} (hh : 3 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    (h : ℕ) * k - (h : ℕ) + 2 ∉ Finset.sumsetSizeSet ℤ h k := by
  refine Set.disjoint_left.mp (Finset.disjoint_Icc_sumsetSizeSet_int h k) (Set.mem_Icc.mpr ?_)
  have hmul : 3 * (h : ℕ) ≤ (h : ℕ) * k := mul_comm k (h : ℕ) ▸ Nat.mul_le_mul_right (h : ℕ) hk
  omega

/-- For all $h \ge 3$ and $k \ge 3$, $\mathcal{R}_{\mathbb{Z}}(h, k)$ is not an interval. -/
theorem sumsetSizeSet_ne_Icc {h : ℕ+} (hh : 3 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    Finset.sumsetSizeSet ℤ h k ≠
      Set.Icc ((h : ℕ) * k - (h : ℕ) + 1) (Nat.choose ((h : ℕ) + k - 1) h) := by
  intro hEq
  have hm := (isGreatest_sumsetSizeSet_int h (by omega)).2 (Finset.mul_mem_sumsetSizeSet_int h hk)
  have hmul : 3 * (h : ℕ) ≤ (h : ℕ) * k := mul_comm k (h : ℕ) ▸ Nat.mul_le_mul_right (h : ℕ) hk
  exact theorem_calc_h_k hh hk (hEq ▸ Set.mem_Icc.mpr (by omega))

/-- Schinina's gap theorem: for all $h \ge 3$ and $k \ge 3$, the integer interval
$[hk - h + 2, hk - 1]$ is disjoint from $\mathcal{R}_{\mathbb{Z}}(h, k)$, while
$hk \in \mathcal{R}_{\mathbb{Z}}(h, k)$. -/
theorem theorem_schinina {h : ℕ+} (hh : 3 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    Disjoint (Set.Icc ((h : ℕ) * k - (h : ℕ) + 2) ((h : ℕ) * k - 1))
        (Finset.sumsetSizeSet ℤ h k) ∧
      (h : ℕ) * k ∈ Finset.sumsetSizeSet ℤ h k := by
  refine ⟨Set.disjoint_left.mpr fun t htIcc htR ↦ ?_, Finset.mul_mem_sumsetSizeSet_int h hk⟩
  obtain ⟨A, hAcard, hAsum⟩ := Finset.mem_sumsetSizeSet_iff.mp htR
  have hlt : (Finset.pnatSumset h A).card < (h : ℕ) * A.card := by
    have hpos : 1 ≤ (h : ℕ) * k := by nlinarith
    rw [hAcard, hAsum]; have := htIcc.2; omega
  have hap : ∃ a d : ℤ, d ≠ 0 ∧
      A = (Finset.range A.card).image (fun i : ℕ ↦ a + (i : ℤ) * d) := by
    by_contra hnap
    have hge := Finset.card_nsmul_ge_mul_of_not_arithProg (h : ℕ) hnap
    rw [← Finset.pnatSumset_eq_nsmul] at hge; omega
  have hmin := (card_pnatSumset_eq_min_iff (by omega : 2 ≤ (h : ℕ))
    (Finset.card_pos.mp (by omega))).mpr hap
  rw [hAcard, hAsum] at hmin; have := htIcc.1; omega

/-! ### 6. Complete classification of $\mathcal{R}_{\mathbb{Z}}(h, 3)$ -/

private def triSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 + p.2 ≤ n

private lemma mem_triSet {n : ℕ} {p : ℕ × ℕ} : p ∈ triSet n ↔ p.1 + p.2 ≤ n := by
  simp only [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]; omega

private lemma card_triSet (n : ℕ) : (triSet n).card = Nat.choose (n + 2) 2 := by
  have hbij : (triSet n).card = (simplex n 3).card :=
    Finset.card_bij (fun p _ ↦ ![n - p.1 - p.2, p.1, p.2])
      (fun p hp ↦ by
        rw [mem_triSet] at hp; rw [mem_simplex_iff, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega)
      (fun _ _ _ _ hEq ↦ Prod.ext (congrFun hEq 1) (congrFun hEq 2))
      (fun x hx ↦ by
        rw [mem_simplex_iff, Fin.sum_univ_three] at hx
        refine ⟨(x 1, x 2), mem_triSet.mpr (by omega), funext fun i ↦ ?_⟩
        fin_cases i <;> first | (simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega) | rfl)
  rw [hbij, card_simplex n (by norm_num : 1 ≤ 3), show n + 3 - 1 = n + 2 by omega,
    ← Nat.choose_symm (by omega : n ≤ n + 2)]
  congr 1; omega

private lemma card_pnatSumset_zero_a_b (h : ℕ+) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (Finset.pnatSumset h ({0, (a : ℤ), (b : ℤ)} : Finset ℤ)).card =
      Nat.choose ((h : ℕ) + 2) 2 -
        Nat.choose (if b ≤ (h : ℕ) then (h : ℕ) - b + 2 else 1) 2 := by
  let v : Fin 3 → ℤ := ![0, (a : ℤ), (b : ℤ)]
  have hv_img : Finset.univ.image v = ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, v]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun hz ↦ by rcases hz with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  let f : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) * (a : ℤ) + (p.2 : ℤ) * (b : ℤ)
  have hsum_eq : Finset.pnatSumset h ({0, (a : ℤ), (b : ℤ)} : Finset ℤ) =
      (triSet (h : ℕ)).image f := by
    rw [← hv_img, pnatSumset_eq_image_dotProd]
    ext z; simp only [Finset.mem_image, mem_simplex_iff, mem_triSet]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ by
        rw [Fin.sum_univ_three] at hx
        exact ⟨(x 1, x 2), by omega, by simpa [dotProd_def, Fin.sum_univ_three, v, f] using hEq⟩,
      fun ⟨p, hp, hEq⟩ ↦ ⟨![(h : ℕ) - p.1 - p.2, p.1, p.2], by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega,
        by simpa [dotProd_def, Fin.sum_univ_three, v, f] using hEq⟩⟩
  let T' : Finset (ℕ × ℕ) := (triSet (h : ℕ)).filter fun p ↦ p.1 < b
  have himg_eq : (triSet (h : ℕ)).image f = T'.image f := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.filter_subset _ _))
    intro z hz; obtain ⟨⟨j, m⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    have hred : ∀ j m, (j, m) ∈ triSet (h : ℕ) → f (j, m) ∈ T'.image f := fun j ↦ by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro m hjm
        by_cases hjb : j < b
        · exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hjm, hjb⟩)
        · have hbj : b ≤ j := not_lt.mp hjb; have hjm' := mem_triSet.mp hjm
          have hfeq : f (j - b, m + a) = f (j, m) := by
            simp only [f]; rw [Nat.cast_sub hbj, Nat.cast_add]; ring
          rw [← hfeq]; exact ih (j - b) (by omega) (m + a) (mem_triSet.mpr (by omega))
    exact hred j m hp
  have hinj : Set.InjOn f (T' : Set (ℕ × ℕ)) := by
    rintro ⟨j₁, m₁⟩ h₁ ⟨j₂, m₂⟩ h₂ hEq
    have hj₁ : j₁ < b := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have hj₂ : j₂ < b := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have hnat : j₁ * a + m₁ * b = j₂ * a + m₂ * b := by simp only [f] at hEq; exact_mod_cast hEq
    have hstep : ∀ {x₁ y₁ x₂ y₂ : ℕ}, x₂ < b → x₁ ≤ x₂ →
        x₁ * a + y₁ * b = x₂ * a + y₂ * b → x₁ = x₂ := fun {x₁ y₁ x₂ y₂} hx₂ hle he ↦ by
      have hm_le : y₂ ≤ y₁ := by nlinarith
      have hmul : (x₂ - x₁) * a = (y₁ - y₂) * b := by zify [hle, hm_le] at he ⊢; linarith
      have hdvd : b ∣ x₂ - x₁ := hcop.symm.dvd_of_dvd_mul_right ⟨y₁ - y₂, by linarith⟩
      have hzero : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    have hj_eq : j₁ = j₂ := (le_total j₁ j₂).elim (fun hle ↦ hstep hj₂ hle hnat)
      (fun hle ↦ (hstep hj₁ hle hnat.symm).symm)
    subst hj_eq
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < b) (by omega)
    subst hm_eq; rfl
  rw [hsum_eq, himg_eq, Finset.card_image_of_injOn hinj]
  have hsplit : T'.card + ((triSet (h : ℕ)).filter fun p ↦ ¬ p.1 < b).card =
      (triSet (h : ℕ)).card :=
    Finset.card_filter_add_card_filter_not (s := triSet (h : ℕ)) (fun p ↦ p.1 < b)
  have hcomp_card : ((triSet (h : ℕ)).filter fun p ↦ ¬ p.1 < b).card =
      Nat.choose (if b ≤ (h : ℕ) then (h : ℕ) - b + 2 else 1) 2 := by
    split_ifs with hbh
    · rw [Finset.card_bij (t := triSet ((h : ℕ) - b)) (fun p _ ↦ (p.1 - b, p.2))
          (fun p hp ↦ by
            obtain ⟨hpT, _⟩ := Finset.mem_filter.mp hp; rw [mem_triSet] at hpT ⊢; omega)
          (fun p₁ h₁ p₂ h₂ hEq ↦ by
            have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
            rcases Prod.mk.inj hEq with ⟨hfst, hsnd⟩; exact Prod.ext (by omega) hsnd)
          (fun q hq ↦ by
            rw [mem_triSet] at hq
            exact ⟨(q.1 + b, q.2), Finset.mem_filter.mpr ⟨mem_triSet.mpr (by omega), by omega⟩,
              Prod.ext (Nat.add_sub_cancel q.1 b) rfl⟩), card_triSet]
    · have hempty : (triSet (h : ℕ)).filter (fun p ↦ ¬ p.1 < b) = ∅ := by
        ext p; simp only [Finset.mem_filter, mem_triSet, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.card_empty]; rfl
  rw [card_triSet, hcomp_card] at hsplit; omega

/-- Complete classification of $h$-fold sumset sizes of $3$-element sets of integers:
$\mathcal{R}_{\mathbb{Z}}(h, 3) = \{\binom{h + 2}{2} - \binom{\ell}{2} : 1 \le \ell \le h\}$. -/
theorem theorem_h_three (h : ℕ+) :
    Finset.sumsetSizeSet ℤ h 3 =
      {t | ∃ ℓ ∈ Set.Icc 1 (h : ℕ), t = Nat.choose ((h : ℕ) + 2) 2 - Nat.choose ℓ 2} := by
  ext t; simp only [Finset.mem_sumsetSizeSet_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨A, hAcard, rfl⟩
    obtain ⟨A', hA'_norm, hAff⟩ :=
      PaperLib.Finset.exists_isNormalized_isAffineEquiv (by omega : 2 ≤ A.card)
    have hA'_card : A'.card = 3 := hAff.card_eq.symm.trans hAcard
    let emb : Fin 3 ↪o ℤ := A'.orderEmbOfFin hA'_card
    have hemb_img : A' = {emb 0, emb 1, emb 2} := by
      ext x; exact ⟨fun hx ↦ by
          obtain ⟨i, rfl⟩ : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
          fin_cases i <;> simp,
        fun hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem A' hA'_card _⟩
    have h01 : emb 0 < emb 1 := emb.strictMono (by decide)
    have h12 : emb 1 < emb 2 := emb.strictMono (by decide)
    have he0 : emb 0 = 0 := by
      have h0mem := hemb_img ▸ hA'_norm.zero_mem
      have hge0 : 0 ≤ emb 0 := hA'_norm.nonneg (Finset.orderEmbOfFin_mem A' hA'_card 0)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem; omega
    let a : ℕ := (emb 1).toNat; let b : ℕ := (emb 2).toNat
    have ha_cast : (a : ℤ) = emb 1 := Int.toNat_of_nonneg (by omega)
    have hb_cast : (b : ℤ) = emb 2 := Int.toNat_of_nonneg (by omega)
    have hA'_eq : A' = {0, (a : ℤ), (b : ℤ)} := by rw [hemb_img, he0, ha_cast, hb_cast]
    have hcop : Nat.Coprime a b := by
      have hgcd := hA'_eq ▸ hA'_norm.gcd_eq_one
      simpa [Nat.Coprime, gcd_eq_nat_gcd] using hgcd
    let ℓ : ℕ := if b ≤ (h : ℕ) then (h : ℕ) - b + 2 else 1
    refine ⟨ℓ, by dsimp [ℓ]; split_ifs <;> [constructor <;> omega; exact ⟨le_rfl, h.pos⟩], ?_⟩
    rw [Finset.pnatSumset_eq_nsmul, hAff.card_nsmul_eq h, ← Finset.pnatSumset_eq_nsmul, hA'_eq,
      card_pnatSumset_zero_a_b h (by omega) (by omega) hcop]
  · rintro ⟨ℓ, ⟨hℓ1, hℓh⟩, rfl⟩
    let b : ℕ := (h : ℕ) + 2 - ℓ
    have hcard : ({0, (1 : ℤ), (b : ℤ)} : Finset ℤ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        (simp; omega)
    refine ⟨{0, (1 : ℤ), (b : ℤ)}, hcard, ?_⟩
    have hite : (if b ≤ (h : ℕ) then (h : ℕ) - b + 2 else 1) = ℓ := by split_ifs <;> omega
    simpa [hite] using card_pnatSumset_zero_a_b h (by norm_num : 0 < 1) (by omega)
      (Nat.coprime_one_left b)

end Papers.arxiv_2505_05329
