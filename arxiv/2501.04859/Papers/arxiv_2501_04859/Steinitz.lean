module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# The Steinitz Lemma (Grinberg–Sevast'yanov Proof)

This module gives an unconditional proof under standard Lean axioms of the **Steinitz Lemma**
(Proposition in `main.tex:425-432` of `arXiv:2501.04859`, due to Sevast'yanov 1978 and
Grinberg–Sevast'yanov 1980, cf. Eisenbrand–Weismantel 2019).

Given any finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E` and
vectors `v_1, …, v_n ∈ E` with `∑_i v_i = 0` and `‖v_i‖ ≤ 1`, there exists a permutation
`σ ∈ Equiv.Perm (Fin n)` such that every prefix sum `∑_{j < k} v_{σ(j)}` has norm at most `d`.

## Main results

* `Papers.arxiv_2501_04859.steinitz_lemma`: Steinitz Lemma for an arbitrary finite-dimensional
  real normed vector space `(E, ‖·‖)`.
* `Papers.arxiv_2501_04859.steinitz_lemma_fin`: specialization to `Fin d → ℝ` with an arbitrary
  norm (`main.tex:425-432`).
* `Papers.arxiv_2501_04859.steinitz_lemma_pi_inf`: specialization to `Fin d → ℝ` with the
  `ℓ_∞` norm, used in the proof of Lemma `lem:steinitz-path` (`main.tex:451-458`).
-/

public section

namespace Papers.arxiv_2501_04859

section GrinbergSevastyanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Grinberg–Sevast'yanov invariant on a subset `A ⊆ Fin n`: there exist weights
`lam : Fin n → ℝ` with `lam i ∈ [0, 1]` on `A`, `∑_{i ∈ A} lam i • v i = 0`, and
`∑_{i ∈ A} lam i = |A| - d`. -/
private def HasSteinitzWeights {n : ℕ} (v : Fin n → E) (d : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ lam : Fin n → ℝ,
    (∀ i ∈ A, 0 ≤ lam i ∧ lam i ≤ 1) ∧
    (∑ i ∈ A, lam i • v i = 0) ∧
    (∑ i ∈ A, lam i = (A.card : ℝ) - (d : ℝ))

private theorem hasSteinitzWeights_univ {n d : ℕ} (v : Fin n → E) (hdn : d ≤ n)
    (hsum : ∑ i : Fin n, v i = 0) :
    HasSteinitzWeights v d Finset.univ := by
  by_cases hn : n = 0
  · subst hn
    have hd0 : d = 0 := Nat.le_zero.mp hdn
    subst hd0
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdnR : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    refine ⟨fun _ => ((n : ℝ) - (d : ℝ)) / (n : ℝ), ?_, ?_, ?_⟩
    · intro _ _
      constructor
      · exact div_nonneg (sub_nonneg.mpr hdnR) hn_pos.le
      · rw [div_le_one hn_pos]
        linarith
    · rw [← Finset.smul_sum, hsum, smul_zero]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hn_pos.ne'

private theorem norm_sum_le_of_hasSteinitzWeights {n d : ℕ} {v : Fin n → E}
    (hnorm : ∀ i, ‖v i‖ ≤ 1) {A : Finset (Fin n)} (hW : HasSteinitzWeights v d A) :
    ‖∑ i ∈ A, v i‖ ≤ (d : ℝ) := by
  obtain ⟨lam, hlam01, hlam_v, hlam_sum⟩ := hW
  have hrewrite : ∑ i ∈ A, v i = ∑ i ∈ A, (1 - lam i) • v i := by
    calc ∑ i ∈ A, v i
        = (∑ i ∈ A, v i) - ∑ i ∈ A, lam i • v i := by rw [hlam_v, sub_zero]
      _ = ∑ i ∈ A, (v i - lam i • v i) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i ∈ A, (1 - lam i) • v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_smul, one_smul]
  rw [hrewrite]
  calc ‖∑ i ∈ A, (1 - lam i) • v i‖
      ≤ ∑ i ∈ A, ‖(1 - lam i) • v i‖ := norm_sum_le _ _
    _ = ∑ i ∈ A, (1 - lam i) * ‖v i‖ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hlam01 i hi).2)]
    _ ≤ ∑ i ∈ A, (1 - lam i) * 1 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (hnorm i) (sub_nonneg.mpr (hlam01 i hi).2)
    _ = ∑ i ∈ A, (1 - lam i) := by simp
    _ = (A.card : ℝ) - ∑ i ∈ A, lam i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (d : ℝ) := by linarith

variable [FiniteDimensional ℝ E]

/-- Key linear-algebra step of Grinberg–Sevast'yanov (1980): if `|A| > finrank ℝ E`, we can erase
one element `i₀ ∈ A` while preserving `HasSteinitzWeights`. -/
private theorem exists_erase_hasSteinitzWeights {n : ℕ} (v : Fin n → E) {A : Finset (Fin n)}
    (hcard : Module.finrank ℝ E < A.card)
    (hW : HasSteinitzWeights v (Module.finrank ℝ E) A) :
    ∃ i₀ ∈ A, HasSteinitzWeights v (Module.finrank ℝ E) (A.erase i₀) := by
  classical
  set d := Module.finrank ℝ E
  set k := A.card
  let P : Set (Fin n → ℝ) :=
    {x | (∀ i ∈ A, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∑ i ∈ A, x i • v i = 0) ∧
      (∑ i ∈ A, x i = (k : ℝ) - 1 - (d : ℝ))}
  let fracSet : (Fin n → ℝ) → Finset (Fin n) := fun x =>
    A.filter fun i => 0 < x i ∧ x i < 1
  have hP_ne : ∃ x, x ∈ P := by
    obtain ⟨lam, hlam01, hlam_v, hlam_sum⟩ := hW
    have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hcard
      linarith
    have hk1d_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 - (d : ℝ) := by
      have : (d + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
      linarith
    set α : ℝ := ((k : ℝ) - 1 - (d : ℝ)) / ((k : ℝ) - (d : ℝ))
    have hα0 : 0 ≤ α := div_nonneg hk1d_nonneg hkd_pos.le
    have hα1 : α ≤ 1 := by
      rw [div_le_one hkd_pos]
      linarith
    refine ⟨fun i => α * lam i, ?_, ?_, ?_⟩
    · intro i hi
      refine ⟨mul_nonneg hα0 (hlam01 i hi).1, ?_⟩
      calc α * lam i ≤ 1 * 1 := mul_le_mul hα1 (hlam01 i hi).2 (hlam01 i hi).1 zero_le_one
        _ = 1 := one_mul 1
    · calc ∑ i ∈ A, (α * lam i) • v i
          = ∑ i ∈ A, α • (lam i • v i) := by
            refine Finset.sum_congr rfl fun i _ => mul_smul α (lam i) (v i)
        _ = α • ∑ i ∈ A, lam i • v i := (Finset.smul_sum).symm
        _ = 0 := by rw [hlam_v, smul_zero]
    · calc ∑ i ∈ A, α * lam i
          = α * ∑ i ∈ A, lam i := (Finset.mul_sum ..).symm
        _ = α * ((k : ℝ) - (d : ℝ)) := by rw [hlam_sum]
        _ = (k : ℝ) - 1 - (d : ℝ) := div_mul_cancel₀ _ hkd_pos.ne'
  have hm_ex : ∃ m : ℕ, ∃ x ∈ P, (fracSet x).card = m := by
    obtain ⟨x, hx⟩ := hP_ne
    exact ⟨(fracSet x).card, x, hx, rfl⟩
  let m₀ := Nat.find hm_ex
  obtain ⟨x, hxP, hxm₀⟩ := Nat.find_spec hm_ex
  set F := fracSet x
  have hF_le : F.card ≤ d + 1 := by
    by_contra hF_gt
    push Not at hF_gt
    let T : (F → ℝ) →ₗ[ℝ] E × ℝ :=
      { toFun := fun w => (∑ i : F, w i • v i.1, ∑ i : F, w i)
        map_add' := fun w₁ w₂ => by
          ext
          · simp [add_smul, Finset.sum_add_distrib]
          · simp [Finset.sum_add_distrib]
        map_smul' := fun r w => by
          ext
          · simp [mul_smul, Finset.smul_sum]
          · simp [Finset.mul_sum] }
    have hnot_inj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hdom : Module.finrank ℝ (F → ℝ) = F.card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have hcod : Module.finrank ℝ (E × ℝ) = d + 1 := by
        rw [Module.finrank_prod, Module.finrank_self]
      omega
    have hker : ∃ w : F → ℝ, w ≠ 0 ∧ T w = 0 := by
      rw [← LinearMap.ker_eq_bot] at hnot_inj
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_inj
      exact ⟨w, hw_ne, LinearMap.mem_ker.mp hw_mem⟩
    obtain ⟨w, hw_ne, hw_ker⟩ := hker
    let w' : Fin n → ℝ := fun i => if h : i ∈ F then w ⟨i, h⟩ else 0
    have hw'_v : ∑ i ∈ A, w' i • v i = 0 := by
      have hFsub : F ⊆ A := Finset.filter_subset _ A
      have hsum_eq : ∑ i ∈ A, w' i • v i = ∑ i ∈ F, w' i • v i := by
        refine (Finset.sum_subset hFsub fun i _ hiF => ?_).symm
        simp [w', hiF]
      rw [hsum_eq, ← Finset.sum_coe_sort F (fun i => w' i • v i)]
      have hcongr : ∑ i : F, w' i.1 • v i.1 = ∑ i : F, w i • v i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w', i.2]
      rw [hcongr]
      exact congrArg Prod.fst hw_ker
    have hw'_sum : ∑ i ∈ A, w' i = 0 := by
      have hFsub : F ⊆ A := Finset.filter_subset _ A
      have hsum_eq : ∑ i ∈ A, w' i = ∑ i ∈ F, w' i := by
        refine (Finset.sum_subset hFsub fun i _ hiF => ?_).symm
        simp [w', hiF]
      rw [hsum_eq, ← Finset.sum_coe_sort F w']
      have hcongr : ∑ i : F, w' i.1 = ∑ i : F, w i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [w', i.2]
      rw [hcongr]
      exact congrArg Prod.snd hw_ker
    let S : Finset (Fin n) := F.filter fun i => w' i ≠ 0
    have hS_ne : S.Nonempty := by
      have hex : ∃ i : F, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨⟨i, hiF⟩, hwi⟩ := hex
      refine ⟨i, Finset.mem_filter.mpr ⟨hiF, ?_⟩⟩
      simpa [w', hiF] using hwi
    let step : Fin n → ℝ := fun i =>
      if 0 < w' i then (1 - x i) / w' i else x i / (-w' i)
    have hstep_pos : ∀ i ∈ S, 0 < step i := by
      intro i hiS
      rcases Finset.mem_filter.mp hiS with ⟨hiF, hwi⟩
      rcases (Finset.mem_filter.mp hiF).2 with ⟨hx0, hx1⟩
      dsimp only [step]
      split_ifs with hpos
      · exact div_pos (sub_pos.mpr hx1) hpos
      · have hneg : w' i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwi
        exact div_pos hx0 (neg_pos.mpr hneg)
    obtain ⟨i₁, hi₁S, hi₁_min⟩ := Finset.exists_min_image S step hS_ne
    set t : ℝ := step i₁
    have ht_pos : 0 < t := hstep_pos i₁ hi₁S
    let y : Fin n → ℝ := fun i => x i + t * w' i
    have hyP : y ∈ P := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hiA
        by_cases hiS : i ∈ S
        · have ht_le : t ≤ step i := hi₁_min i hiS
          rcases Finset.mem_filter.mp hiS with ⟨hiF, hwi⟩
          rcases (Finset.mem_filter.mp hiF).2 with ⟨hx0, hx1⟩
          dsimp only [step] at ht_le
          dsimp only [y]
          split_ifs at ht_le with hpos
          · have hmul : t * w' i ≤ 1 - x i := (le_div_iff₀ hpos).mp ht_le
            have htw_pos : 0 < t * w' i := mul_pos ht_pos hpos
            constructor <;> linarith
          · have hneg : w' i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwi
            have hmul : t * (-w' i) ≤ x i := (le_div_iff₀ (neg_pos.mpr hneg)).mp ht_le
            have htw_neg : t * w' i < 0 := mul_neg_of_pos_of_neg ht_pos hneg
            constructor <;> linarith
        · have hw0 : w' i = 0 := by
            by_cases hiF : i ∈ F
            · by_contra hne
              exact hiS (Finset.mem_filter.mpr ⟨hiF, hne⟩)
            · simp [w', hiF]
          simp only [y, hw0, mul_zero, add_zero]
          exact hxP.1 i hiA
      · calc ∑ i ∈ A, y i • v i
            = ∑ i ∈ A, (x i • v i + (t * w' i) • v i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [y]
              rw [add_smul]
          _ = (∑ i ∈ A, x i • v i) + t • ∑ i ∈ A, w' i • v i := by
              rw [Finset.sum_add_distrib, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => mul_smul t (w' i) (v i)
          _ = 0 := by rw [hxP.2.1, hw'_v, smul_zero, add_zero]
      · calc ∑ i ∈ A, y i
            = (∑ i ∈ A, x i) + t * ∑ i ∈ A, w' i := by
              simp only [y, Finset.sum_add_distrib, Finset.mul_sum]
          _ = (k : ℝ) - 1 - (d : ℝ) := by rw [hxP.2.2, hw'_sum, mul_zero, add_zero]
    have hFy_sub : fracSet y ⊆ F := by
      intro i hi
      by_contra hiF
      have hw0 : w' i = 0 := by simp [w', hiF]
      rcases Finset.mem_filter.mp hi with ⟨hiA, hy0, hy1⟩
      simp only [y, hw0, mul_zero, add_zero] at hy0 hy1
      exact hiF (Finset.mem_filter.mpr ⟨hiA, hy0, hy1⟩)
    have hi₁_not_Fy : i₁ ∉ fracSet y := by
      intro hi₁_mem
      rcases (Finset.mem_filter.mp hi₁_mem).2 with ⟨hy0, hy1⟩
      rcases Finset.mem_filter.mp hi₁S with ⟨_, hwi⟩
      dsimp only [y, t, step] at hy0 hy1
      split_ifs at hy0 hy1 with hpos
      · have hval : x i₁ + (1 - x i₁) / w' i₁ * w' i₁ = 1 := by
          rw [div_mul_cancel₀ _ hpos.ne']
          ring
        linarith
      · have hneg : w' i₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwi
        have hval : x i₁ + x i₁ / (-w' i₁) * w' i₁ = 0 := by
          have : x i₁ / (-w' i₁) * w' i₁ = -(x i₁ / (-w' i₁) * (-w' i₁)) := by ring
          rw [this, div_mul_cancel₀ _ (neg_pos.mpr hneg).ne']
          ring
        linarith
    have hlt : (fracSet y).card < m₀ := by
      dsimp only [m₀]
      rw [← hxm₀]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hFy_sub, fun heq =>
          hi₁_not_Fy (heq ▸ (Finset.mem_filter.mp hi₁S).1)⟩)
    exact Nat.find_min hm_ex hlt ⟨y, hyP, rfl⟩
  have hex_zero : ∃ i₀ ∈ A, x i₀ = 0 := by
    by_contra hno
    push Not at hno
    have hx_pos : ∀ i ∈ A, 0 < x i := fun i hi =>
      lt_of_le_of_ne (hxP.1 i hi).1 (Ne.symm (hno i hi))
    let O : Finset (Fin n) := A.filter fun i => x i = 1
    have hdisj : Disjoint O F := by
      rw [Finset.disjoint_left]
      intro i hiO hiF
      have h1 : x i = 1 := (Finset.mem_filter.mp hiO).2
      have hlt : x i < 1 := (Finset.mem_filter.mp hiF).2.2
      linarith
    have hunion : O ∪ F = A := by
      ext i
      simp only [Finset.mem_union, O, F, fracSet, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        have hle := (hxP.1 i hi).2
        have hgt := hx_pos i hi
        rcases eq_or_lt_of_le hle with h1 | hlt
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, hgt, hlt⟩
    have hcard_eq : O.card + F.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum_split : ∑ i ∈ A, x i = (O.card : ℝ) + ∑ i ∈ F, x i := by
      rw [← hunion, Finset.sum_union hdisj]
      congr 1
      calc ∑ i ∈ O, x i = ∑ _i ∈ O, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (O.card : ℝ) := by simp
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe, Finset.card_empty, add_zero] at hcard_eq
      rw [hFe, Finset.sum_empty, add_zero, hcard_eq] at hsum_split
      linarith [hxP.2.2]
    · have hFsum_pos : 0 < ∑ i ∈ F, x i :=
        Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2.1) hFne
      have hO_ge : (k : ℝ) - 1 - (d : ℝ) ≤ (O.card : ℝ) := by
        have h1 : (O.card : ℝ) + (F.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard_eq
        have h2 : (F.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hF_le
        linarith
      linarith [hxP.2.2]
  obtain ⟨i₀, hi₀A, hxi₀⟩ := hex_zero
  refine ⟨i₀, hi₀A, x, ?_, ?_, ?_⟩
  · intro i hi
    exact hxP.1 i (Finset.mem_of_mem_erase hi)
  · have h := Finset.add_sum_erase A (fun i => x i • v i) hi₀A
    rw [hxi₀, zero_smul, zero_add] at h
    rw [h, hxP.2.1]
  · have h := Finset.add_sum_erase A x hi₀A
    rw [hxi₀, zero_add] at h
    rw [h, hxP.2.2, Finset.card_erase_of_mem hi₀A]
    have hk1 : 1 ≤ k := Nat.one_le_of_lt hcard
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - ((1 : ℕ) : ℝ))
    rw [hcast]

private theorem exists_ordering_of_hasSteinitzWeights {n : ℕ} (v : Fin n → E)
    (hnorm : ∀ i, ‖v i‖ ≤ 1) :
    ∀ (m : ℕ) (A : Finset (Fin n)), A.card = Module.finrank ℝ E + m →
      HasSteinitzWeights v (Module.finrank ℝ E) A →
      ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = A ∧
        ∀ k ≤ l.length, ‖((l.take k).map v).sum‖ ≤ (Module.finrank ℝ E : ℝ)
  | 0, A, hcard, _ => by
    have htoFinset : A.toList.toFinset = A := by
      ext x
      simp
    refine ⟨A.toList, A.nodup_toList, htoFinset, fun k hk => ?_⟩
    have hlen : (A.toList.take k).length = k := by
      rw [List.length_take, min_eq_left hk]
    have htri : ∀ l : List (Fin n), ‖(l.map v).sum‖ ≤ (l.length : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc ‖v a + (t.map v).sum‖
            ≤ ‖v a‖ + ‖(t.map v).sum‖ := norm_add_le _ _
          _ ≤ 1 + (t.length : ℝ) := add_le_add (hnorm a) ih
          _ = (t.length : ℝ) + 1 := add_comm _ _
    calc ‖((A.toList.take k).map v).sum‖
        ≤ ((A.toList.take k).length : ℝ) := htri _
      _ = (k : ℝ) := by rw [hlen]
      _ ≤ (A.toList.length : ℝ) := Nat.cast_le.mpr hk
      _ = (Module.finrank ℝ E : ℝ) := by
          rw [Finset.length_toList, hcard, add_zero]
  | m + 1, A, hcard, hW => by
    have hgt : Module.finrank ℝ E < A.card := by omega
    obtain ⟨i₀, hi₀A, hW'⟩ := exists_erase_hasSteinitzWeights v hgt hW
    have hcard' : (A.erase i₀).card = Module.finrank ℝ E + m := by
      rw [Finset.card_erase_of_mem hi₀A]
      omega
    obtain ⟨l', hl'_nodup, hl'_set, hl'_bound⟩ :=
      exists_ordering_of_hasSteinitzWeights v hnorm m (A.erase i₀) hcard' hW'
    have hi₀_not_l' : i₀ ∉ l' := by
      intro hmem
      have : i₀ ∈ A.erase i₀ := hl'_set ▸ List.mem_toFinset.mpr hmem
      exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨l' ++ [i₀], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hl'_nodup, List.nodup_singleton i₀, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      intro heq
      exact hi₀_not_l' (heq ▸ ha)
    · ext a
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, hl'_set, Finset.mem_erase, Finset.mem_insert,
        Finset.notMem_empty, or_false]
      by_cases h : a = i₀
      · subst h
        simp [hi₀A]
      · simp [h]
    · intro k hk
      rw [List.length_append, List.length_singleton] at hk
      by_cases hkle : k ≤ l'.length
      · rw [List.take_append_of_le_length hkle]
        exact hl'_bound k hkle
      · have hkeq : k = l'.length + 1 := by omega
        subst hkeq
        have htake : (l' ++ [i₀]).take (l'.length + 1) = l' ++ [i₀] := by
          rw [List.take_of_length_le (by simp)]
        rw [htake]
        have hsum_eq : ((l' ++ [i₀]).map v).sum = ∑ i ∈ A, v i := by
          have hnodup : (l' ++ [i₀]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hl'_nodup, List.nodup_singleton i₀, fun a ha b hb => ?_⟩
            rw [List.mem_singleton.mp hb]
            intro heq
            exact hi₀_not_l' (heq ▸ ha)
          have hset : (l' ++ [i₀]).toFinset = A := by
            ext a
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_union, hl'_set, Finset.mem_erase, Finset.mem_insert,
              Finset.notMem_empty, or_false]
            by_cases h : a = i₀
            · subst h
              simp [hi₀A]
            · simp [h]
          rw [← hset, List.sum_toFinset _ hnodup]
        rw [hsum_eq]
        exact norm_sum_le_of_hasSteinitzWeights hnorm hW

/-- **Steinitz Lemma** (Sevast'yanov 1978; Grinberg–Sevast'yanov 1980; Proposition in
`main.tex:425-432`): for any finite-dimensional real normed vector space `E` and any family
`v : Fin n → E` with `∑ i, v i = 0` and `‖v i‖ ≤ 1`, there exists a permutation
`σ : Equiv.Perm (Fin n)` such that every prefix sum `∑_{i < k} v (σ i)` has norm at most
`Module.finrank ℝ E`. -/
theorem steinitz_lemma {n : ℕ} (v : Fin n → E)
    (hsum : ∑ i : Fin n, v i = 0) (hnorm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n →
      ‖∑ i : Fin n with i.val < k, v (σ i)‖ ≤ (Module.finrank ℝ E : ℝ) := by
  by_cases hdn : Module.finrank ℝ E ≤ n
  · have hW := hasSteinitzWeights_univ v hdn hsum
    have hcard : (Finset.univ : Finset (Fin n)).card =
        Module.finrank ℝ E + (n - Module.finrank ℝ E) := by
      simp [Nat.add_sub_of_le hdn]
    obtain ⟨l, hl_nodup, hl_set, hl_bound⟩ :=
      exists_ordering_of_hasSteinitzWeights v hnorm (n - Module.finrank ℝ E) Finset.univ hcard hW
    have hlen : l.length = n := by
      have := congrArg Finset.card hl_set
      rw [List.toFinset_card_of_nodup hl_nodup, Finset.card_univ, Fintype.card_fin] at this
      exact this
    let f : Fin n → Fin n := fun i => l[i.val]'(hlen.symm ▸ i.isLt)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hidx := (List.Nodup.getElem_inj_iff hl_nodup).mp hij
      exact Fin.ext hidx
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, fun k hk => ?_⟩
    have hsum_eq : ∑ i : Fin n with i.val < k, v (σ i) = ((l.take k).map v).sum := by
      have htake_len : (l.take k).length = k := by
        rw [List.length_take, hlen, min_eq_left hk]
      have hlist : ((l.take k).map v).sum =
          ∑ j : Fin k, v ((l.take k)[j.val]'(htake_len.symm ▸ j.isLt)) := by
        have hofFn : (l.take k).map v =
            List.ofFn fun j : Fin k => v ((l.take k)[j.val]'(htake_len.symm ▸ j.isLt)) := by
          refine List.ext_getElem ?_ fun idx h1 h2 => ?_
          · simp [hlen, hk]
          · simp
        rw [hofFn, Fin.sum_ofFn]
      rw [hlist]
      refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (·.val < k)) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro i hi
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        change v (f i) = v ((l.take k)[i.val]'(htake_len.symm ▸ hik))
        simp [f, List.getElem_take]
    rw [hsum_eq]
    exact hl_bound k (hlen.symm ▸ hk)
  · refine ⟨Equiv.refl (Fin n), fun k hk => ?_⟩
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < k).card ≤ Module.finrank ℝ E := by
      calc (Finset.univ.filter fun i : Fin n => i.val < k).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
        _ ≤ Module.finrank ℝ E := Nat.le_of_not_le hdn
    calc ‖∑ i : Fin n with i.val < k, v (Equiv.refl (Fin n) i)‖
        ≤ ∑ i : Fin n with i.val < k, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n with _i.val < k, (1 : ℝ) := Finset.sum_le_sum fun i _ => hnorm i
      _ = ((Finset.univ.filter fun i : Fin n => i.val < k).card : ℝ) := by simp
      _ ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_le.mpr hcard_lt

end GrinbergSevastyanov

/-- **Steinitz Lemma on `ℝ^d` with an arbitrary norm** (`main.tex:425-432`):
for any norm structure `[NormedAddCommGroup E]` and `[NormedSpace ℝ E]` on `E = (Fin d → ℝ)`
whose scalar multiplication and addition agree with the standard vector-space structure
(captured by any `E ≃ₗ[ℝ] (Fin d → ℝ)`), `Module.finrank ℝ E = d` and every zero-sum family
of unit-ball vectors can be permuted so all prefix sums have norm at most `d`. -/
theorem steinitz_lemma_fin {d n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin d → ℝ)) (v : Fin n → E)
    (hsum : ∑ i : Fin n, v i = 0) (hnorm : ∀ i : Fin n, ‖v i‖ ≤ 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n →
      ‖∑ i : Fin n with i.val < k, v (σ i)‖ ≤ (d : ℝ) := by
  have : FiniteDimensional ℝ E := Module.Finite.equiv e.symm
  have hdim : Module.finrank ℝ E = d := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  simpa only [hdim] using steinitz_lemma v hsum hnorm

/-- **Steinitz Lemma in `(ℝ^d, ‖·‖_∞)`** (`main.tex:451-458`): for vectors `v : Fin n → Fin d → ℝ`
with `∑ i, v i = 0` and `∀ i r, |v i r| ≤ 1`, there is a permutation `σ ∈ Equiv.Perm (Fin n)`
such that every coordinate of every prefix sum `∑_{i < k} v (σ i) r` has absolute value `≤ d`. -/
theorem steinitz_lemma_pi_inf {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hsum : ∑ i : Fin n, v i = 0) (hnorm : ∀ i r, |v i r| ≤ 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : ℕ, k ≤ n → ∀ r : Fin d,
      |∑ i : Fin n with i.val < k, v (σ i) r| ≤ (d : ℝ) := by
  have hnorm' : ∀ i : Fin n, ‖v i‖ ≤ 1 := by
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    simpa [Real.norm_eq_abs] using hnorm i r
  obtain ⟨σ, hσ⟩ := steinitz_lemma_fin (LinearEquiv.refl ℝ (Fin d → ℝ)) v hsum hnorm'
  refine ⟨σ, fun k hk r => ?_⟩
  have hbound := hσ k hk
  have hcoord : ‖(∑ i : Fin n with i.val < k, v (σ i)) r‖ ≤ (d : ℝ) :=
    (norm_le_pi_norm _ r).trans hbound
  simpa [Finset.sum_apply, Real.norm_eq_abs] using hcoord

end Papers.arxiv_2501_04859
