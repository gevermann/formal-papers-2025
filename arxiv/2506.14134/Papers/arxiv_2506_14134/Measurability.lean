module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.Density
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurability Closure Properties and Examples (arXiv:2506.14134)

This module proves Example 2.8 (`ex:dyck2`) and Lemma 2.9 (`lem:closure`) of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`, Section 2),
including compiling counterexamples for the two Case-1 qualifications on `lem:closure`
(extensivity requires density-bearing languages; `Ext(C)` is closed under Boolean operations
and quotients, while `RExt(C) = Ext(C) ∩ REG_A` is a local variety of regular languages).
-/

public section

namespace Papers.arxiv_2506_14134

open Filter Topology

/-! ### 4. Example 2.8 (`ex:dyck2`) and Lemma 2.9 (`lem:closure`) with Case-1 Counterexamples -/

/-- The language `E = {w ∈ Bool* | |w|_true = |w|_false}` (Example 2.8, `ex:dyck2`). -/
def equalCountLang : Language Bool :=
  {w : List Bool | w.count true = w.count false}

/-- **Example 2.8 (`ex:dyck2`, part 1)**: `E = {w ∈ {a,b}* | |w|_a = |w|_b}` is
`Gcom`-measurable. -/
theorem equalCountLang_mem_ext_commGroupLang :
    equalCountLang ∈ ext (commGroupLang Bool) := by
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set m := max k 2 with hm_def
  have hm_pos : 0 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  let η : FreeMonoid Bool →* Multiplicative (ZMod m) :=
    FreeMonoid.lift fun b ↦ if b then Multiplicative.ofAdd (1 : ZMod m)
      else Multiplicative.ofAdd (-1 : ZMod m)
  have hsurj : Function.Surjective η := by
    intro z
    refine ⟨FreeMonoid.ofList (List.replicate (Multiplicative.toAdd z).val true), ?_⟩
    have hrep : ∀ n : ℕ,
        η (FreeMonoid.ofList (List.replicate n true)) = Multiplicative.ofAdd (n : ZMod m) := by
      intro n
      induction n with
      | zero =>
        simp only [List.replicate_zero, FreeMonoid.ofList_nil, map_one, Nat.cast_zero]
        rfl
      | succ n ih =>
        rw [List.replicate_succ]
        have hcons : FreeMonoid.ofList (true :: List.replicate n true) =
            FreeMonoid.of true * FreeMonoid.ofList (List.replicate n true) := rfl
        rw [hcons, map_mul, ih]
        simp only [η, FreeMonoid.lift_eval_of, ↓reduceIte, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
    rw [hrep, ZMod.natCast_zmod_val]
    rfl
  let L_m : Language Bool := (η ∘ FreeMonoid.ofList) ⁻¹' {1}
  have hzero_mem : (0 : Language Bool) ∈ commGroupLang Bool := by
    rw [mem_commGroupLang_iff]
    exact ⟨PUnit, inferInstance, inferInstance,
      recognizes_iff.mpr ⟨1, ∅, rfl⟩⟩
  have hLm_mem : L_m ∈ commGroupLang Bool := by
    rw [mem_commGroupLang_iff]
    exact ⟨Multiplicative (ZMod m), inferInstance, inferInstance,
      recognizes_iff.mpr ⟨η, {1}, rfl⟩⟩
  have hη_count : ∀ w : List Bool,
      η (FreeMonoid.ofList w) =
        Multiplicative.ofAdd ((w.count true : ZMod m) - (w.count false : ZMod m)) := by
    intro w
    induction w with
    | nil =>
      simp only [FreeMonoid.ofList_nil, map_one, List.count_nil, Nat.cast_zero, sub_self]
      rfl
    | cons b t ih =>
      have hcons : FreeMonoid.ofList (b :: t) = FreeMonoid.of b * FreeMonoid.ofList t := rfl
      rw [hcons, map_mul, ih]
      cases b
      · simp only [η, FreeMonoid.lift_eval_of, Bool.false_eq_true, ↓reduceIte,
          List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
          Nat.cast_add, Nat.cast_one, ← ofAdd_add]
        congr 1
        ring
      · simp only [η, FreeMonoid.lift_eval_of, ↓reduceIte,
          List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
          Nat.cast_add, Nat.cast_one, ← ofAdd_add]
        congr 1
        ring
  have hsub : equalCountLang ≤ L_m := by
    intro w hw
    change η (FreeMonoid.ofList w) = 1
    rw [hη_count w]
    have hcw : w.count true = w.count false := hw
    rw [hcw, sub_self]
    rfl
  have hLm_dens : HasDensity L_m ((m : ℝ)⁻¹) := by
    have h := hasDensity_group_fiber η hsurj (1 : Multiplicative (ZMod m))
    simpa [ZMod.card m] using h
  refine ⟨0, hzero_mem, L_m, hLm_mem, bot_le, hsub, 0, (m : ℝ)⁻¹, hasDensity_zero, hLm_dens, ?_⟩
  rw [sub_zero]
  have hm_gt : 1 / ε < (m : ℝ) := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_left k 2))
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [inv_lt_comm₀ hm_posR hε]
  rwa [one_div] at hm_gt

/-- **Example 2.8 (`ex:dyck2`, part 2)**: `equalCountLang` is not regular. -/
theorem not_isRegular_equalCountLang : ¬ equalCountLang.IsRegular := by
  intro hreg
  have hfin := Language.IsRegular.finite_range_leftQuotient hreg
  have hinj :
      Function.Injective (fun n : ℕ ↦ equalCountLang.leftQuotient (List.replicate n true)) := by
    intro m n hEq
    dsimp only at hEq
    have hmem : List.replicate m false ∈ equalCountLang.leftQuotient (List.replicate m true) := by
      rw [Language.mem_leftQuotient]
      change (List.replicate m true ++ List.replicate m false).count true =
        (List.replicate m true ++ List.replicate m false).count false
      simp [List.count_append, List.count_replicate]
    rw [hEq, Language.mem_leftQuotient] at hmem
    change (List.replicate n true ++ List.replicate m false).count true =
      (List.replicate n true ++ List.replicate m false).count false at hmem
    simp [List.count_append, List.count_replicate] at hmem
    exact hmem.symm
  have hinf :
      (Set.range (fun n : ℕ ↦ equalCountLang.leftQuotient (List.replicate n true))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun n : ℕ ↦ equalCountLang.leftQuotient (List.replicate n true)) ⊆
      Set.range equalCountLang.leftQuotient := by
    rintro _ ⟨n, rfl⟩
    exact ⟨List.replicate n true, rfl⟩
  exact hinf (hfin.subset hsub)

/-- `Gcom_A` is a local variety of regular languages (Section 2.2). -/
theorem commGroupLang_isLocalVariety (α : Type) : IsLocalVariety (commGroupLang α) := by
  rw [isLocalVariety_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    rw [mem_commGroupLang_iff] at hL
    obtain ⟨G, _, _, hrec⟩ := hL
    exact isRegular_of_recognizes hrec
  · rw [isBoolClosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_commGroupLang_iff]
      exact ⟨PUnit, inferInstance, inferInstance,
        recognizes_iff.mpr ⟨1, ∅, rfl⟩⟩
    · intro L hL
      rw [mem_commGroupLang_iff] at hL ⊢
      obtain ⟨G, _, _, hrec⟩ := hL
      exact ⟨G, inferInstance, inferInstance, recognizes_compl hrec⟩
    · intro L₁ hL₁ L₂ hL₂
      rw [mem_commGroupLang_iff] at hL₁ hL₂ ⊢
      obtain ⟨G₁, _, _, hrec₁⟩ := hL₁
      obtain ⟨G₂, _, _, hrec₂⟩ := hL₂
      exact ⟨G₁ × G₂, inferInstance, inferInstance, recognizes_add hrec₁ hrec₂⟩
  · intro L hL u
    rw [mem_commGroupLang_iff] at hL
    obtain ⟨G, _, _, hrec⟩ := hL
    rw [mem_commGroupLang_iff, mem_commGroupLang_iff]
    exact ⟨⟨G, inferInstance, inferInstance, recognizes_leftQuotient hrec u⟩,
      ⟨G, inferInstance, inferInstance, recognizes_rightQuotient hrec u⟩⟩

/-- **Lemma 2.9 (`lem:closure`, monotonicity)**: `C ⊆ D → Ext(C) ⊆ Ext(D)`. -/
theorem ext_mono {α : Type} [Fintype α] [Nonempty α] {C D : Set (Language α)} (hCD : C ⊆ D) :
    ext C ⊆ ext D := by
  intro L hL
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL ⊢
  intro ε hε
  obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := hL ε hε
  exact ⟨K, hCD hKC, M, hCD hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩

/-- **Lemma 2.9 (`lem:closure`, extensivity — repaired)**: `C ⊆ Ext(C)` whenever every language in
`C` has a density. -/
theorem ext_extensive_of_hasDensity {α : Type} [Fintype α] [Nonempty α] {C : Set (Language α)}
    (hC : ∀ L ∈ C, ∃ r : ℝ, HasDensity L r) : C ⊆ ext C := by
  intro L hLC
  rw [mem_ext_iff, isCMeasurable_iff_forall_eps]
  intro ε hε
  obtain ⟨r, hr⟩ := hC L hLC
  exact ⟨L, hLC, L, hLC, le_rfl, le_rfl, r, r, hr, hr, by linarith⟩

/-- Extensivity of `Ext` on any family of regular languages. -/
theorem ext_extensive_of_regular {α : Type} [Fintype α] [Nonempty α] {C : Set (Language α)}
    (hC : ∀ L ∈ C, L.IsRegular) : C ⊆ ext C :=
  ext_extensive_of_hasDensity fun L hL ↦ exists_density_of_isRegular (hC L hL)

/-- **Lemma 2.9 (`lem:closure`, idempotence)**: `Ext(Ext(C)) = Ext(C)`. -/
theorem ext_idemp {α : Type} [Fintype α] [Nonempty α] (C : Set (Language α)) :
    ext (ext C) = ext C := by
  apply Set.Subset.antisymm
  · intro L hL
    rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL ⊢
    intro ε hε
    obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := hL (ε / 3) (by linarith)
    rw [mem_ext_iff] at hKC hMC
    obtain ⟨K', hK'C, K₂, _, hK'K, hKK₂, rK', rK2, hrK', hrK2, hdiffK⟩ :=
      (isCMeasurable_iff_forall_eps.mp hKC) (ε / 3) (by linarith)
    obtain ⟨M₁, _, M', hM'C, hM₁M, hMM', rM1, rM', hrM1, hrM', hdiffM⟩ :=
      (isCMeasurable_iff_forall_eps.mp hMC) (ε / 3) (by linarith)
    have hrK_le : rK ≤ rK2 := hrK.mono hKK₂ hrK2
    have hrM1_le : rM1 ≤ rM := hrM1.mono hM₁M hrM
    exact ⟨K', hK'C, M', hM'C, hK'K.trans hKL, hLM.trans hMM', rK', rM', hrK', hrM',
      by linarith⟩
  · exact ext_extensive_of_hasDensity fun L hL ↦
      ⟨_, hasDensity_of_isCMeasurable (mem_ext_iff.mp hL)⟩

/-- Oscillating-length language `{w | ∃ k, 9^k ≤ |w| < 3 · 9^k}` lacking a density. -/
def noDensityLang (α : Type) : Language α :=
  {w : List α | ∃ k : ℕ, 9 ^ k ≤ w.length ∧ w.length < 3 * 9 ^ k}

/-- `noDensityLang α` has no Cesàro density over any finite nonempty alphabet `α`. -/
theorem not_exists_hasDensity_noDensityLang {α : Type} [Fintype α] [Nonempty α] :
    ¬ ∃ r : ℝ, HasDensity (noDensityLang α) r := by
  classical
  rintro ⟨r, hr⟩
  have hfreq_one : ∀ j : ℕ, (∃ k : ℕ, 9 ^ k ≤ j ∧ j < 3 * 9 ^ k) →
      lengthFreq (noDensityLang α) j = 1 := by
    intro j hj
    rw [lengthFreq_eq]
    have hfilt : (Finset.univ.filter fun w : Fin j → α ↦
        List.ofFn w ∈ noDensityLang α) = Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change ∃ k : ℕ, 9 ^ k ≤ (List.ofFn w).length ∧ (List.ofFn w).length < 3 * 9 ^ k
      simpa only [List.length_ofFn] using hj
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ j := by positivity
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      div_self hpos.ne']
  have hfreq_zero : ∀ j : ℕ, ¬ (∃ k : ℕ, 9 ^ k ≤ j ∧ j < 3 * 9 ^ k) →
      lengthFreq (noDensityLang α) j = 0 := by
    intro j hj
    rw [lengthFreq_eq]
    have hfilt : (Finset.univ.filter fun w : Fin j → α ↦
        List.ofFn w ∈ noDensityLang α) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hmem
      change ∃ k : ℕ, 9 ^ k ≤ (List.ofFn w).length ∧ (List.ofFn w).length < 3 * 9 ^ k at hmem
      rw [List.length_ofFn] at hmem
      exact hj hmem
    simp [hfilt]
  have hhi : ∀ m : ℕ, (2 : ℝ) / 3 ≤ densityAvg (noDensityLang α) (3 * 9 ^ m) := by
    intro m
    rw [densityAvg_eq]
    have hsub : Finset.Ico (9 ^ m) (3 * 9 ^ m) ⊆ Finset.range (3 * 9 ^ m) := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hsum_ge : (2 * 9 ^ m : ℝ) ≤ ∑ j ∈ Finset.range (3 * 9 ^ m),
        lengthFreq (noDensityLang α) j := by
      calc
        (2 * 9 ^ m : ℝ) = ((Finset.Ico (9 ^ m) (3 * 9 ^ m)).card : ℝ) := by
          rw [Nat.card_Ico]
          have hsub_nat : 3 * 9 ^ m - 9 ^ m = 2 * 9 ^ m := by omega
          rw [hsub_nat]
          push_cast
          ring
        _ = ∑ _j ∈ Finset.Ico (9 ^ m) (3 * 9 ^ m), (1 : ℝ) := by simp
        _ = ∑ j ∈ Finset.Ico (9 ^ m) (3 * 9 ^ m), lengthFreq (noDensityLang α) j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact (hfreq_one j ⟨m, Finset.mem_Ico.mp hj⟩).symm
        _ ≤ ∑ j ∈ Finset.range (3 * 9 ^ m), lengthFreq (noDensityLang α) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ lengthFreq_nonneg _ j
    have hpos : (0 : ℝ) < (3 * 9 ^ m : ℕ) := Nat.cast_pos.mpr (by positivity)
    calc
      (2 : ℝ) / 3 = ((3 * 9 ^ m : ℕ) : ℝ)⁻¹ * (2 * 9 ^ m : ℝ) := by
        push_cast
        have h9 : (9 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h9]
      _ ≤ ((3 * 9 ^ m : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (3 * 9 ^ m), lengthFreq (noDensityLang α) j :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hpos.le)
  have hlo : ∀ m : ℕ, densityAvg (noDensityLang α) (9 ^ (m + 1)) ≤ (1 : ℝ) / 3 := by
    intro m
    rw [densityAvg_eq]
    have hzero_tail : ∀ j ∈ Finset.range (9 ^ (m + 1)), 3 * 9 ^ m ≤ j →
        lengthFreq (noDensityLang α) j = 0 := by
      intro j hj hge
      have hlt : j < 9 ^ (m + 1) := Finset.mem_range.mp hj
      apply hfreq_zero j
      rintro ⟨k, hk1, hk2⟩
      by_cases hkm : k ≤ m
      · have hpow : 9 ^ k ≤ 9 ^ m := Nat.pow_le_pow_right (by omega) hkm
        omega
      · push Not at hkm
        have hpow : 9 ^ (m + 1) ≤ 9 ^ k := Nat.pow_le_pow_right (by omega) hkm
        omega
    have hsum_le : ∑ j ∈ Finset.range (9 ^ (m + 1)), lengthFreq (noDensityLang α) j ≤
        (3 * 9 ^ m : ℝ) := by
      have hsub : Finset.range (3 * 9 ^ m) ⊆ Finset.range (9 ^ (m + 1)) := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        have : 3 * 9 ^ m < 9 ^ (m + 1) := by
          rw [pow_succ']
          have : 0 < 9 ^ m := by positivity
          omega
        omega
      calc
        ∑ j ∈ Finset.range (9 ^ (m + 1)), lengthFreq (noDensityLang α) j
            = ∑ j ∈ Finset.range (3 * 9 ^ m), lengthFreq (noDensityLang α) j := by
              symm
              refine Finset.sum_subset hsub fun j hj1 hj2 ↦ ?_
              apply hzero_tail j hj1
              rw [Finset.mem_range] at hj2
              omega
        _ ≤ ∑ _j ∈ Finset.range (3 * 9 ^ m), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ lengthFreq_le_one _ j
        _ = (3 * 9 ^ m : ℝ) := by simp
    have hpos : (0 : ℝ) < (9 ^ (m + 1) : ℕ) := Nat.cast_pos.mpr (by positivity)
    calc
      ((9 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (9 ^ (m + 1)), lengthFreq (noDensityLang α) j
          ≤ ((9 ^ (m + 1) : ℕ) : ℝ)⁻¹ * (3 * 9 ^ m : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)
      _ = (1 : ℝ) / 3 := by
        push_cast
        rw [pow_succ']
        have h9 : (9 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h9]
        ring
  have ht1 : Tendsto (fun m : ℕ ↦ 3 * 9 ^ m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have hpow : m ≤ 9 ^ m := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 9))
      omega⟩
  have ht2 : Tendsto (fun m : ℕ ↦ 9 ^ (m + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have hpow : m + 1 ≤ 9 ^ (m + 1) := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 9))
      omega⟩
  rw [hasDensity_iff] at hr
  have hr_ge : (2 : ℝ) / 3 ≤ r := ge_of_tendsto (hr.comp ht1) (Eventually.of_forall hhi)
  have hr_le : r ≤ (1 : ℝ) / 3 := le_of_tendsto (hr.comp ht2) (Eventually.of_forall hlo)
  linarith

/-- **Case-1 Counterexample to unrestricted extensivity in Lemma 2.9 (`lem:closure`)**:
for `C = {noDensityLang α} ⊆ 2^{A*}`, `C ⊈ Ext(C)`. -/
theorem not_ext_extensive_unrestricted {α : Type} [Fintype α] [Nonempty α] :
    ∃ C : Set (Language α), ¬ (C ⊆ ext C) := by
  refine ⟨{noDensityLang α}, fun hsub ↦ ?_⟩
  have hmem : noDensityLang α ∈ ext {noDensityLang α} := hsub rfl
  exact not_exists_hasDensity_noDensityLang
    ⟨_, hasDensity_of_isCMeasurable (mem_ext_iff.mp hmem)⟩

/-- If `C` is Boolean-closed and every language in `C` has a density, then `Ext(C)` is
Boolean-closed. -/
theorem ext_isBoolClosed_of_isBoolClosed {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} (hC : IsBoolClosed C) (hdens : ∀ L ∈ C, ∃ r : ℝ, HasDensity L r) :
    IsBoolClosed (ext C) := by
  rw [isBoolClosed_iff] at hC ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact ext_extensive_of_hasDensity hdens hC.1
  · intro L hL
    rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL ⊢
    intro ε hε
    obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ := hL ε hε
    exact ⟨Mᶜ, hC.2.1 M hMC, Kᶜ, hC.2.1 K hKC, compl_le_compl hLM, compl_le_compl hKL,
      1 - rM, 1 - rK, hrM.compl, hrK.compl, by linarith⟩
  · intro L₁ hL₁ L₂ hL₂
    rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL₁ hL₂ ⊢
    intro ε hε
    obtain ⟨K₁, hK₁C, M₁, hM₁C, hK₁L₁, hL₁M₁, rK₁, rM₁, hrK₁, hrM₁, hdiff₁⟩ :=
      hL₁ (ε / 2) (by linarith)
    obtain ⟨K₂, hK₂C, M₂, hM₂C, hK₂L₂, hL₂M₂, rK₂, rM₂, hrK₂, hrM₂, hdiff₂⟩ :=
      hL₂ (ε / 2) (by linarith)
    have hK_mem : K₁ + K₂ ∈ C := hC.2.2 K₁ hK₁C K₂ hK₂C
    have hM_mem : M₁ + M₂ ∈ C := hC.2.2 M₁ hM₁C M₂ hM₂C
    obtain ⟨rK, hrK⟩ := hdens (K₁ + K₂) hK_mem
    obtain ⟨rM, hrM⟩ := hdens (M₁ + M₂) hM_mem
    have hK_le_M : K₁ + K₂ ≤ M₁ + M₂ :=
      sup_le_sup (hK₁L₁.trans hL₁M₁) (hK₂L₂.trans hL₂M₂)
    have hsdiff_sub : (M₁ + M₂) - (K₁ + K₂) ≤ (M₁ - K₁) + (M₂ - K₂) := by
      intro w hw
      change w ∈ (M₁ + M₂) - (K₁ + K₂) at hw
      change w ∈ (M₁ - K₁) + (M₂ - K₂)
      simp only [Language.mem_sub, Language.mem_add] at hw ⊢
      tauto
    have hsdiff_dens : HasDensity ((M₁ + M₂) - (K₁ + K₂)) (rM - rK) := hrK.sdiff hK_le_M hrM
    have h1_sdiff : HasDensity (M₁ - K₁) (rM₁ - rK₁) := hrK₁.sdiff (hK₁L₁.trans hL₁M₁) hrM₁
    have h2_sdiff : HasDensity (M₂ - K₂) (rM₂ - rK₂) := hrK₂.sdiff (hK₂L₂.trans hL₂M₂) hrM₂
    have hsum_ub : rM - rK ≤ (rM₁ - rK₁) + (rM₂ - rK₂) := by
      refine le_of_tendsto_of_tendsto (hasDensity_iff.mp hsdiff_dens)
        ((hasDensity_iff.mp h1_sdiff).add (hasDensity_iff.mp h2_sdiff))
        (Eventually.of_forall fun n ↦ ?_)
      exact (densityAvg_mono hsdiff_sub n).trans (densityAvg_add_le _ _ n)
    exact ⟨K₁ + K₂, hK_mem, M₁ + M₂, hM_mem, sup_le_sup hK₁L₁ hK₂L₂, sup_le_sup hL₁M₁ hL₂M₂,
      rK, rM, hrK, hrM, by linarith⟩

/-- **Lemma 2.9 (`lem:closure`, Boolean & quotient closure)**: if `C` is a local variety, then
`Ext(C)` is closed under Boolean operations and left/right quotients. -/
theorem ext_closed_bool_quotient_of_isLocalVariety {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} (hC : IsLocalVariety C) :
    IsBoolClosed (ext C) ∧
      (∀ L ∈ ext C, ∀ u : List α, L.leftQuotient u ∈ ext C ∧ rightQuotient L u ∈ ext C) := by
  rw [isLocalVariety_iff] at hC
  have hdens : ∀ L ∈ C, ∃ r : ℝ, HasDensity L r :=
    fun L hL ↦ exists_density_of_isRegular (hC.1 L hL)
  refine ⟨ext_isBoolClosed_of_isBoolClosed hC.2.1 hdens, fun L hL u ↦ ⟨?_, ?_⟩⟩
  · rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL ⊢
    intro ε hε
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ u.length := by positivity
    obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ :=
      hL (ε / (Fintype.card α : ℝ) ^ u.length) (div_pos hε hpos)
    have hKu : K.leftQuotient u ∈ C := (hC.2.2 K hKC u).1
    have hMu : M.leftQuotient u ∈ C := (hC.2.2 M hMC u).1
    obtain ⟨rKu, hrKu⟩ := hdens _ hKu
    obtain ⟨rMu, hrMu⟩ := hdens _ hMu
    have hKLu : K.leftQuotient u ≤ L.leftQuotient u := fun w hw ↦ hKL hw
    have hLMu : L.leftQuotient u ≤ M.leftQuotient u := fun w hw ↦ hLM hw
    have hKMu : K.leftQuotient u ≤ M.leftQuotient u := hKLu.trans hLMu
    have hsdiff_sub : ({u} : Language α) * (M.leftQuotient u - K.leftQuotient u) * {[]} ≤
        M - K := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := mem_mul_singleton_mul.mp hw
      simp only [List.append_nil, Language.mem_sub, Language.mem_leftQuotient] at hy ⊢
      exact hy
    have hscaled : HasDensity (({u} : Language α) * (M.leftQuotient u - K.leftQuotient u) * {[]})
        ((rMu - rKu) * ((Fintype.card α : ℝ) ^ (u.length + ([] : List α).length))⁻¹) :=
      (hrKu.sdiff hKMu hrMu).mul_singleton_mul u []
    have hMK_sdiff : HasDensity (M - K) (rM - rK) := hrK.sdiff (hKL.trans hLM) hrM
    have hle : (rMu - rKu) * ((Fintype.card α : ℝ) ^ u.length)⁻¹ ≤ rM - rK := by
      simpa only [List.length_nil, add_zero] using hscaled.mono hsdiff_sub hMK_sdiff
    have hlt : rMu - rKu < ε := by
      have hmul : (rMu - rKu) * ((Fintype.card α : ℝ) ^ u.length)⁻¹ <
          ε / (Fintype.card α : ℝ) ^ u.length := lt_of_le_of_lt hle hdiff
      rw [div_eq_mul_inv] at hmul
      exact lt_of_mul_lt_mul_right hmul (inv_nonneg.mpr hpos.le)
    exact ⟨K.leftQuotient u, hKu, M.leftQuotient u, hMu, hKLu, hLMu, rKu, rMu, hrKu, hrMu, hlt⟩
  · rw [mem_ext_iff, isCMeasurable_iff_forall_eps] at hL ⊢
    intro ε hε
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ u.length := by positivity
    obtain ⟨K, hKC, M, hMC, hKL, hLM, rK, rM, hrK, hrM, hdiff⟩ :=
      hL (ε / (Fintype.card α : ℝ) ^ u.length) (div_pos hε hpos)
    have hKu : rightQuotient K u ∈ C := (hC.2.2 K hKC u).2
    have hMu : rightQuotient M u ∈ C := (hC.2.2 M hMC u).2
    obtain ⟨rKu, hrKu⟩ := hdens _ hKu
    obtain ⟨rMu, hrMu⟩ := hdens _ hMu
    have hKLu : rightQuotient K u ≤ rightQuotient L u :=
      fun w hw ↦ mem_rightQuotient.mpr (hKL (mem_rightQuotient.mp hw))
    have hLMu : rightQuotient L u ≤ rightQuotient M u :=
      fun w hw ↦ mem_rightQuotient.mpr (hLM (mem_rightQuotient.mp hw))
    have hKMu : rightQuotient K u ≤ rightQuotient M u := hKLu.trans hLMu
    have hsdiff_sub : ({[]} : Language α) * (rightQuotient M u - rightQuotient K u) * {u} ≤
        M - K := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := mem_mul_singleton_mul.mp hw
      simp only [List.nil_append, Language.mem_sub, mem_rightQuotient] at hy ⊢
      exact hy
    have hscaled : HasDensity (({[]} : Language α) * (rightQuotient M u - rightQuotient K u) * {u})
        ((rMu - rKu) * ((Fintype.card α : ℝ) ^ (([] : List α).length + u.length))⁻¹) :=
      (hrKu.sdiff hKMu hrMu).mul_singleton_mul [] u
    have hMK_sdiff : HasDensity (M - K) (rM - rK) := hrK.sdiff (hKL.trans hLM) hrM
    have hle : (rMu - rKu) * ((Fintype.card α : ℝ) ^ u.length)⁻¹ ≤ rM - rK := by
      simpa only [List.length_nil, zero_add] using hscaled.mono hsdiff_sub hMK_sdiff
    have hlt : rMu - rKu < ε := by
      have hmul : (rMu - rKu) * ((Fintype.card α : ℝ) ^ u.length)⁻¹ <
          ε / (Fintype.card α : ℝ) ^ u.length := lt_of_le_of_lt hle hdiff
      rw [div_eq_mul_inv] at hmul
      exact lt_of_mul_lt_mul_right hmul (inv_nonneg.mpr hpos.le)
    exact ⟨rightQuotient K u, hKu, rightQuotient M u, hMu, hKLu, hLMu, rKu, rMu, hrKu, hrMu, hlt⟩

/-- **Lemma 2.9 (`lem:closure`, local-variety closure — repaired)**: if `C` is a local variety,
then `RExt(C) = Ext(C) ∩ REG_A` is a local variety. -/
theorem rext_isLocalVariety {α : Type} [Fintype α] [Nonempty α]
    {C : Set (Language α)} (hC : IsLocalVariety C) :
    IsLocalVariety (rext C) := by
  have hExt := ext_closed_bool_quotient_of_isLocalVariety hC
  have hBool := isBoolClosed_iff.mp hExt.1
  rw [isLocalVariety_iff]
  refine ⟨fun _ hL ↦ (mem_rext_iff.mp hL).2, ?_, ?_⟩
  · rw [isBoolClosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_rext_iff]
      refine ⟨mem_ext_iff.mp hBool.1, isRegular_of_recognizes (M := Unit) ?_⟩
      exact recognizes_iff.mpr ⟨1, ∅, rfl⟩
    · intro L hL
      rw [mem_rext_iff] at hL ⊢
      have _ : Finite L.SyntacticMonoid :=
        (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL.2
      have hrec : Recognizes L.SyntacticMonoid L :=
        recognizes_iff.mpr ⟨L.homSyntacticMonoid,
          (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
      exact ⟨mem_ext_iff.mp (hBool.2.1 L (mem_ext_iff.mpr hL.1)),
        isRegular_of_recognizes (recognizes_compl hrec)⟩
    · intro L₁ hL₁ L₂ hL₂
      rw [mem_rext_iff] at hL₁ hL₂ ⊢
      have _ : Finite L₁.SyntacticMonoid :=
        (Language.IsRegular.iff_finite_syntacticMonoid L₁).mp hL₁.2
      have _ : Finite L₂.SyntacticMonoid :=
        (Language.IsRegular.iff_finite_syntacticMonoid L₂).mp hL₂.2
      have hrec₁ : Recognizes L₁.SyntacticMonoid L₁ :=
        recognizes_iff.mpr ⟨L₁.homSyntacticMonoid,
          (L₁.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₁, syntacticMonoid_recognizes L₁⟩
      have hrec₂ : Recognizes L₂.SyntacticMonoid L₂ :=
        recognizes_iff.mpr ⟨L₂.homSyntacticMonoid,
          (L₂.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L₂, syntacticMonoid_recognizes L₂⟩
      exact ⟨mem_ext_iff.mp (hBool.2.2 L₁ (mem_ext_iff.mpr hL₁.1) L₂ (mem_ext_iff.mpr hL₂.1)),
        isRegular_of_recognizes (recognizes_add hrec₁ hrec₂)⟩
  · intro L hL u
    rw [mem_rext_iff] at hL
    have hrec : Recognizes L.SyntacticMonoid L :=
      recognizes_iff.mpr ⟨L.homSyntacticMonoid,
        (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L, syntacticMonoid_recognizes L⟩
    have _ : Finite L.SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid L).mp hL.2
    rw [mem_rext_iff, mem_rext_iff]
    exact ⟨⟨mem_ext_iff.mp (hExt.2 L (mem_ext_iff.mpr hL.1) u).1,
        isRegular_of_recognizes (recognizes_leftQuotient hrec u)⟩,
      ⟨mem_ext_iff.mp (hExt.2 L (mem_ext_iff.mpr hL.1) u).2,
        isRegular_of_recognizes (recognizes_rightQuotient hrec u)⟩⟩

/-- **Case-1 Counterexample to regularity of `Ext(C)` in Lemma 2.9 (`lem:closure`)**:
`Gcom_{Bool}` is a local variety, yet `Ext(Gcom_{Bool})` is not a local variety (as defined in
Section 2.2, a family of *regular* languages) because `equalCountLang ∈ Ext(Gcom_{Bool}) \ REG`. -/
theorem not_ext_isLocalVariety_commGroupLang :
    IsLocalVariety (commGroupLang Bool) ∧ ¬ IsLocalVariety (ext (commGroupLang Bool)) := by
  refine ⟨commGroupLang_isLocalVariety Bool, fun hloc ↦ ?_⟩
  exact not_isRegular_equalCountLang
    ((isLocalVariety_iff.mp hloc).1 equalCountLang equalCountLang_mem_ext_commGroupLang)

end Papers.arxiv_2506_14134

