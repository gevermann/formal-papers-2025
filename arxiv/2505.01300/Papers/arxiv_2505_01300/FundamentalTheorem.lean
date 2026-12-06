module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.CubeAverageDiff
public import Papers.arxiv_2505_01300.JointAbsContinuity

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fundamental Theorem of Calculus for Jointly Absolutely Continuous Functions

This module proves that every jointly absolutely continuous function on `Icc a b ⊆ Fin n → ℝ`
has Hardy-Krause bounded variation, shows that vanishing almost-everywhere joint derivative forces
vanishing joint increment, and derives the multivariate Fundamental Theorem of Calculus
`∫ x in Icc a b, jointDeriv f x = jointIncrement f a b`.

## Main declarations

* `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.isJointBVOn`.
* `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.jointIncrement_eq_zero_of_ae_jointDeriv_eq_zero`
* `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.integral_jointDeriv_eq`

## Source correspondence

Formalized from `main.tex` (Section 1, Corollary 1.9 at
lines 193–198; Appendix A.2, Lemmas A.2–A.3 and Proof of Corollary 1.9 at lines 983–1056).
-/

public section

open Filter Set MeasureTheory
open scoped Topology BoxIntegral ENNReal Function

namespace Papers.arxiv_2505_01300

section FundamentalTheorem

variable {n : ℕ}

/-! ### Bounded variation, vanishing derivative criterion, and Fundamental Theorem of Calculus -/

private lemma volume_Icc_lt_top' (a b : Fin n → ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma eTotalVariation_eq_sum_grid_aux (f : (Fin n → ℝ) → ℝ)
    {N : ℕ} (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i)) :
    ∀ k ≤ n,
      eTotalVariation f (fun i ↦ x i 0) (fun i ↦ x i (Fin.last N)) =
        ∑ p : {i : Fin n // i.1 < k} → Fin N,
          eTotalVariation f
            (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
            (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)) := by
  intro k hk
  induction k with
  | zero =>
    have huniq : Unique ({i : Fin n // i.1 < 0} → Fin N) := by
      have : IsEmpty {i : Fin n // i.1 < 0} := ⟨fun ⟨_, hi⟩ ↦ Nat.not_lt_zero _ hi⟩
      infer_instance
    rw [Fintype.sum_unique]
    congr 1
  | succ k ih =>
    rw [ih (Nat.le_of_lt hk)]
    let i₀ : Fin n := ⟨k, hk⟩
    let i₀sub : {i : Fin n // i.1 < k + 1} := ⟨i₀, Nat.lt_succ_self k⟩
    have hsplit_grid : ∀ (m : ℕ) (hm : m ≤ N) (p : {i : Fin n // i.1 < k} → Fin N),
        eTotalVariation f
          (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
          (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q.1 < m),
          eTotalVariation f
            (Function.update
              (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
              i₀ (x i₀ q.castSucc))
            (Function.update
              (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N))
              i₀ (x i₀ q.succ))) +
          eTotalVariation f
            (Function.update
              (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
              i₀ (x i₀ ⟨m, Nat.lt_succ_of_le hm⟩))
            (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)) := by
      intro m hm p
      induction m with
      | zero =>
        have hf0 : Finset.univ.filter (fun q : Fin N ↦ q.1 < 0) = ∅ := by
          ext q; simp
        have hupd : Function.update
            (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
            i₀ (x i₀ ⟨0, Nat.zero_lt_succ N⟩) =
            fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0 := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [i₀, Fin.zero_eta]
          · simp [hi]
        rw [hf0, Finset.sum_empty, zero_add, hupd]
      | succ m ihm =>
        let qm : Fin N := ⟨m, hm⟩
        let lo₀ : Fin n → ℝ := fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0
        let hi₀ : Fin n → ℝ :=
          fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)
        let lo_m := Function.update lo₀ i₀ (x i₀ qm.castSucc)
        have hle_m : lo_m ≤ hi₀ := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            have hnk : ¬i₀.1 < k := by simp [i₀]
            simp only [lo_m, Function.update_self, hi₀, hnk, ↓reduceDIte]
            exact (hx i₀).monotone (Fin.le_last _)
          · dsimp only [lo_m]
            rw [Function.update_of_ne hi]
            dsimp only [lo₀, hi₀]
            split_ifs with hlt
            · exact (hx i).monotone (p ⟨i, hlt⟩).castSucc_lt_succ.le
            · exact (hx i).monotone (Fin.zero_le _)
        have hcm_mem : x i₀ qm.succ ∈ Icc (lo_m i₀) (hi₀ i₀) := by
          have hnk : ¬i₀.1 < k := by simp [i₀]
          simp only [lo_m, Function.update_self, hi₀, hnk, ↓reduceDIte]
          exact ⟨(hx i₀).monotone qm.castSucc_lt_succ.le, (hx i₀).monotone (Fin.le_last _)⟩
        have hsplit := eTotalVariation_split_coord f hle_m i₀ hcm_mem
        have hupd_lo : Function.update lo_m i₀ (x i₀ qm.succ) =
            Function.update lo₀ i₀ (x i₀ ⟨m + 1, Nat.lt_succ_of_le hm⟩) := by
          ext i
          by_cases hi : i = i₀
          · subst hi; simp [lo_m, qm, Fin.succ]
          · simp [lo_m, hi]
        have hfil_succ :
            Finset.univ.filter (fun q : Fin N ↦ q.1 < m + 1) =
              insert qm (Finset.univ.filter (fun q : Fin N ↦ q.1 < m)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hq
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
            · exact Or.inr h
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | hq)
            · exact Nat.lt_succ_self m
            · exact Nat.lt_succ_of_lt hq
        have hnot_mem : qm ∉ Finset.univ.filter (fun q : Fin N ↦ q.1 < m) := by
          simp [qm]
        rw [ihm (Nat.le_of_lt hm)]
        change (∑ q ∈ Finset.univ.filter (fun q : Fin N ↦ q.1 < m),
            eTotalVariation f (Function.update lo₀ i₀ (x i₀ q.castSucc))
              (Function.update hi₀ i₀ (x i₀ q.succ))) + eTotalVariation f lo_m hi₀ = _
        rw [hsplit, hupd_lo, hfil_succ, Finset.sum_insert hnot_mem, add_left_comm, ← add_assoc]
    have hsplit_full : ∀ p : {i : Fin n // i.1 < k} → Fin N,
        eTotalVariation f
          (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
          (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)) =
        ∑ q : Fin N,
          eTotalVariation f
            (Function.update
              (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
              i₀ (x i₀ q.castSucc))
            (Function.update
              (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N))
              i₀ (x i₀ q.succ)) := by
      intro p
      have hs := hsplit_grid N le_rfl p
      have hfilN : Finset.univ.filter (fun q : Fin N ↦ q.1 < N) = Finset.univ := by
        ext q; simp
      have hzero : eTotalVariation f
          (Function.update
            (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).castSucc else x i 0)
            i₀ (x i₀ ⟨N, Nat.lt_succ_self N⟩))
          (fun i ↦ if h : i.1 < k then x i (p ⟨i, h⟩).succ else x i (Fin.last N)) = 0 := by
        refine eTotalVariation_eq_zero_of_le f (i := i₀) ?_
        have hnk : ¬i₀.1 < k := by simp [i₀]
        simp [hnk, Fin.last]
      rw [hfilN, hzero, add_zero] at hs
      exact hs
    simp_rw [hsplit_full]
    let e : ({i : Fin n // i.1 < k + 1} → Fin N) ≃
        ({i : Fin n // i.1 < k} → Fin N) × Fin N :=
      { toFun := fun p ↦ (fun j ↦ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩, p i₀sub)
        invFun := fun pq j ↦
          if h : j.1 < k then pq.1 ⟨j.1, h⟩ else pq.2
        left_inv := fun p ↦ by
          ext j
          dsimp only
          split_ifs with hj
          · rfl
          · have hjk : j.1 < k + 1 := j.2
            have hk_eq : j.1 = k := by omega
            have hjeq : j = i₀sub := Subtype.ext (Fin.ext hk_eq)
            subst hjeq; rfl
        right_inv := fun ⟨p, q⟩ ↦ by
          ext j
          · simp [j.2]
          · simp [i₀sub, i₀] }
    rw [← Fintype.sum_prod_type',
      ← Fintype.sum_equiv e
        (fun p ↦ eTotalVariation f
          (fun i ↦ if h : i.1 < k + 1 then x i (p ⟨i, h⟩).castSucc else x i 0)
          (fun i ↦ if h : i.1 < k + 1 then x i (p ⟨i, h⟩).succ else x i (Fin.last N)))
        (fun pq ↦ eTotalVariation f
          (Function.update (fun i ↦ if h : i.1 < k then x i (pq.1 ⟨i, h⟩).castSucc else x i 0)
            i₀ (x i₀ pq.2.castSucc))
          (Function.update
            (fun i ↦ if h : i.1 < k then x i (pq.1 ⟨i, h⟩).succ else x i (Fin.last N))
            i₀ (x i₀ pq.2.succ)))
        (fun p ↦ ?_)]
    congr 1 <;> ext i <;> by_cases hi : i = i₀
    · subst hi; simp [e, i₀, i₀sub]
    · have hik_iff : i.1 < k ↔ i.1 < k + 1 := by
        have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        omega
      by_cases hik : i.1 < k
      · have hik' : i.1 < k + 1 := hik_iff.mp hik
        simp [e, hi, hik, hik']
      · have hik' : ¬i.1 < k + 1 := fun h ↦ hik (hik_iff.mpr h)
        simp [e, hi, hik, hik']
    · subst hi; simp [e, i₀, i₀sub]
    · have hik_iff : i.1 < k ↔ i.1 < k + 1 := by
        have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
        omega
      by_cases hik : i.1 < k
      · have hik' : i.1 < k + 1 := hik_iff.mp hik
        simp [e, hi, hik, hik']
      · have hik' : ¬i.1 < k + 1 := fun h ↦ hik (hik_iff.mpr h)
        simp [e, hi, hik, hik']

private lemma eTotalVariation_eq_sum_grid (f : (Fin n → ℝ) → ℝ)
    {N : ℕ} (x : Fin n → Fin (N + 1) → ℝ) (hx : ∀ i, StrictMono (x i)) :
    eTotalVariation f (fun i ↦ x i 0) (fun i ↦ x i (Fin.last N)) =
      ∑ p : Fin n → Fin N,
        eTotalVariation f (fun i ↦ x i (p i).castSucc) (fun i ↦ x i (p i).succ) := by
  have h := eTotalVariation_eq_sum_grid_aux f x hx n le_rfl
  let e : (Fin n → Fin N) ≃ ({i : Fin n // i.1 < n} → Fin N) :=
    { toFun := fun p i ↦ p i.1
      invFun := fun q i ↦ q ⟨i, i.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [h]
  refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
  congr 1 <;> ext i <;> simp [e, i.isLt]

/-- Every jointly absolutely continuous function on `Icc a b` is of Hardy-Krause bounded variation
on `Icc a b`. -/
theorem IsJointAbsContinuousOn.isJointBVOn {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) : IsJointBVOn f a b := by
  by_cases hab_lt : ∀ i, a i < b i
  · cases n with
    | zero =>
      rw [isJointBVOn_iff, eTotalVariation_def]
      have hle : (⨆ (N : ℕ) (_ : 0 < N) (x : Fin 0 → Fin (N + 1) → ℝ)
          (_ : ∀ i, StrictMono (x i)) (_ : ∀ i, x i 0 = a i) (_ : ∀ i, x i (Fin.last N) = b i),
          ∑ k : Fin 0 → Fin N,
            ENNReal.ofReal
              |jointIncrement f (fun i ↦ x i (k i).castSucc) (fun i ↦ x i (k i).succ)|) ≤
          ENNReal.ofReal |f ![]| := by
        refine iSup₂_le fun N hN ↦ iSup_le fun x ↦ iSup_le fun _ ↦
          iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
        have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        rw [Fintype.sum_unique]
        have hpt :
            jointIncrement f (fun i ↦ x i ((default : Fin 0 → Fin N) i).castSucc)
              (fun i ↦ x i ((default : Fin 0 → Fin N) i).succ) = f ![] := by
          rw [jointIncrement_def]
          have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
            ext s; simp [Finset.eq_empty_of_isEmpty]
          rw [huniv, Finset.sum_singleton, Finset.card_empty]
          simp [Subsingleton.elim _ (![] : Fin 0 → ℝ)]
        simp only [hpt]
        exact le_rfl
      exact hle.trans_lt ENNReal.ofReal_lt_top
    | succ m =>
      rw [isJointAbsContinuousOn_iff] at hf
      obtain ⟨δ, hδ, hspec⟩ := hf 1 zero_lt_one
      have hvol_pos : 0 < volume.real (Icc a b) := by
        rw [measureReal_def, Real.volume_Icc_pi]
        have hprod_pos : 0 < ∏ i : Fin (m + 1), (b i - a i) :=
          Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab_lt i)
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (sub_pos.mpr (hab_lt i)).le,
          ENNReal.toReal_ofReal hprod_pos.le]
        exact hprod_pos
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (volume.real (Icc a b) / δ)
      have hM_pos : 0 < M := by
        by_contra hle
        have hM0 : M = 0 := by omega
        subst hM0
        have hdiv : 0 < volume.real (Icc a b) / δ := div_pos hvol_pos hδ
        linarith
      let x : Fin (m + 1) → Fin (M + 1) → ℝ :=
        fun i j ↦ a i + (j : ℝ) / (M : ℝ) * (b i - a i)
      have hx_mono : ∀ i, StrictMono (x i) := by
        intro i j₁ j₂ hj
        dsimp only [x]
        gcongr
        · exact sub_pos.mpr (hab_lt i)
        · exact Nat.cast_lt.mpr hj
      have hx0 : (fun i ↦ x i 0) = a := by ext i; simp [x]
      have hxN : (fun i ↦ x i (Fin.last M)) = b := by
        ext i
        dsimp only [x]
        rw [Fin.val_last, div_self (Nat.cast_ne_zero.mpr hM_pos.ne'), one_mul, add_sub_cancel]
      have hcell_lt : ∀ p : Fin (m + 1) → Fin M,
          eTotalVariation f (fun i ↦ x i (p i).castSucc) (fun i ↦ x i (p i).succ) ≤ 1 := by
        intro p
        rw [eTotalVariation_eq_iSup_pairwiseDisjoint_interior]
        refine iSup_le fun k ↦ iSup_le fun c ↦ iSup_le fun d ↦
          iSup_le fun hcd ↦ iSup_le fun hsub ↦ iSup_le fun hdisj ↦ ?_
        have hbox_vol :
            volume.real (Icc (fun i ↦ x i (p i).castSucc) (fun i ↦ x i (p i).succ)) < δ := by
          have hlen : ∀ i, x i (p i).succ - x i (p i).castSucc = (b i - a i) / M := by
            intro i
            dsimp only [x]
            rw [Fin.val_succ, Fin.val_castSucc]
            push_cast
            field_simp [Nat.cast_ne_zero.mpr hM_pos.ne']
            ring
          rw [measureReal_def, Real.volume_Icc_pi]
          simp_rw [hlen]
          have hprod_nn : 0 ≤ ∏ i : Fin (m + 1), (b i - a i) / (M : ℝ) :=
            Finset.prod_nonneg fun i _ ↦ div_nonneg (sub_pos.mpr (hab_lt i)).le (Nat.cast_nonneg M)
          rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
              div_nonneg (sub_pos.mpr (hab_lt i)).le (Nat.cast_nonneg M),
            ENNReal.toReal_ofReal hprod_nn]
          have hprod_eq : (∏ i : Fin (m + 1), (b i - a i) / (M : ℝ)) =
              (∏ i : Fin (m + 1), (b i - a i)) / (M : ℝ) ^ (m + 1) := by
            simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
              inv_pow]
          have hvol_eq : volume.real (Icc a b) = ∏ i : Fin (m + 1), (b i - a i) := by
            rw [measureReal_def, Real.volume_Icc_pi]
            have hnn' : ∀ i, 0 ≤ b i - a i := fun i ↦ sub_nonneg.mpr (hab_lt i).le
            rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn' i,
              ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hnn' i)]
          rw [hprod_eq, ← hvol_eq]
          have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
          have hpow_ge : (M : ℝ) ≤ (M : ℝ) ^ (m + 1) :=
            le_self_pow₀ hM_ge1 (Nat.succ_ne_zero m)
          have h1 : volume.real (Icc a b) / (M : ℝ) ^ (m + 1) ≤
              volume.real (Icc a b) / (M : ℝ) :=
            div_le_div_of_nonneg_left hvol_pos.le (by exact_mod_cast hM_pos) hpow_ge
          have h2 : volume.real (Icc a b) / (M : ℝ) < δ :=
            (div_lt_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < M)).mpr
              (by nlinarith [(div_lt_iff₀ hδ).mp hM_gt])
          exact h1.trans_lt h2
        have hbox_sub : Icc (fun i ↦ x i (p i).castSucc) (fun i ↦ x i (p i).succ) ⊆ Icc a b := by
          rw [← hx0, ← hxN]
          exact Icc_subset_Icc (fun i ↦ (hx_mono i).monotone (Fin.zero_le _))
            (fun i ↦ (hx_mono i).monotone (Fin.le_last _))
        have hvol_sum : ∑ j : Fin k, volume.real (Icc (c j) (d j)) < δ := by
          have hle_un : ∑ j : Fin k, volume.real (Icc (c j) (d j)) ≤
              volume.real (Icc (fun i ↦ x i (p i).castSucc) (fun i ↦ x i (p i).succ)) := by
            rw [← measureReal_iUnion_Icc_eq_sum c d hdisj]
            exact measureReal_mono (iUnion_subset hsub)
              (volume_Icc_lt_top' _ _).ne
          exact hle_un.trans_lt hbox_vol
        have hlt := hspec k c d hcd (fun j ↦ (hsub j).trans hbox_sub) hdisj hvol_sum
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ abs_nonneg _]
        exact (ENNReal.ofReal_le_ofReal hlt.le).trans_eq ENNReal.ofReal_one
      have hgrid := eTotalVariation_eq_sum_grid f x hx_mono
      rw [hx0, hxN] at hgrid
      rw [isJointBVOn_iff, hgrid]
      exact (Finset.sum_le_sum fun p _ ↦ hcell_lt p).trans_lt (by simp [ENNReal.natCast_lt_top])
  · rw [isJointBVOn_iff, eTotalVariation_eq_zero_of_not_lt f hab_lt]
    exact ENNReal.zero_lt_top

/-- If `f` is jointly absolutely continuous on `Icc a b` (`a ≤ b`) and `jointDeriv f x = 0` almost
everywhere on `Icc a b`, then `jointIncrement f a b = 0`. -/
theorem IsJointAbsContinuousOn.jointIncrement_eq_zero_of_ae_jointDeriv_eq_zero
    {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hf : IsJointAbsContinuousOn f a b)
    (hab : a ≤ b) (hz : ∀ᵐ x ∂(volume.restrict (Icc a b)), jointDeriv f x = 0) :
    jointIncrement f a b = 0 := by
  by_cases hab_lt : ∀ i, a i < b i
  · cases n with
    | zero =>
      have hae : ∀ᵐ x ∂(volume.restrict (Icc a b)), HasJointDerivAt f 0 x := by
        have hbv : IsJointBVOn f a b := hf.isJointBVOn
        filter_upwards [hbv.ae_jointDifferentiableAt, hz] with x hx hzx
        rw [← hzx]
        exact hx.hasJointDerivAt
      have hne0 : (volume.restrict (Icc a b)) ≠ 0 := by
        have hIcc : Icc a b = univ :=
          eq_univ_of_forall fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        rw [hIcc, Measure.restrict_univ]
        intro hvol0
        have hu : volume (Icc a b) = 1 := by
          rw [Real.volume_Icc_pi]
          simp
        rw [hIcc, hvol0] at hu
        simp at hu
      have hnebot : Filter.NeBot (ae (volume.restrict (Icc a b))) := by
        rw [ae_neBot]
        exact hne0
      obtain ⟨x, hx_deriv⟩ := @Filter.Eventually.exists _ _ _ hnebot hae
      have htend := (hasJointDerivAt_iff f 0 x).mp hx_deriv
      have hconst : ∀ h : ℝ, jointIncrement f x (x + fun _ ↦ h) / h ^ 0 = jointIncrement f a b := by
        intro h
        simp only [pow_zero, div_one]
        congr 1 <;> exact Subsingleton.elim _ _
      simp_rw [hconst] at htend
      exact tendsto_nhds_unique tendsto_const_nhds htend
    | succ m =>
      classical
      by_contra hne
      have hpos_inc : 0 < |jointIncrement f a b| := abs_pos.mpr hne
      let ε₀ : ℝ := |jointIncrement f a b| / 2
      have hε₀ : 0 < ε₀ := half_pos hpos_inc
      have hbv : IsJointBVOn f a b := hf.isJointBVOn
      rw [isJointAbsContinuousOn_iff] at hf
      obtain ⟨δ₀, hδ₀, hspec⟩ := hf ε₀ hε₀
      let r : ℝ := ε₀ / (2 * (volume.real (Icc a b) + 1))
      have hr_pos : 0 < r := by
        have hden : 0 < 2 * (volume.real (Icc a b) + 1) := by positivity
        exact div_pos hε₀ hden
      let S : Set (Fin (m + 1) → ℝ) := {x ∈ interior (Icc a b) | HasJointDerivAt f 0 x}
      have hS_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), x ∈ S := by
        filter_upwards [ae_restrict_interior_Icc a b, hbv.ae_jointDifferentiableAt, hz]
          with x hx_int hx_diff hzx
        refine ⟨hx_int, ?_⟩
        rw [← hzx]
        exact hx_diff.hasJointDerivAt
      have hIcc_diff_S : volume (Icc a b \ S) = 0 := by
        have hset : Icc a b \ S = {x | ¬(x ∈ Icc a b → x ∈ S)} := by
          ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_imp]
        rw [hset, ← ae_iff, ← ae_restrict_iff' measurableSet_Icc]
        exact hS_ae
      have hint_lt : volume (interior (Icc a b)) < ⊤ :=
        (measure_mono interior_subset).trans_lt (volume_Icc_lt_top' a b)
      let P : (Fin (m + 1) → ℝ) → ℝ → Prop := fun x h ↦
        |jointIncrement f x (x + fun _ ↦ h)| < r * h ^ (m + 1)
      have hP : ∀ x ∈ S, ∀ t > 0, ∃ h ∈ Ioo 0 t,
          Icc (quadrantLower x (fun _ ↦ true) h) (quadrantUpper x (fun _ ↦ true) h) ⊆
            interior (Icc a b) ∧ P x h := by
        intro x ⟨hx_int, hx_deriv⟩ t ht
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
        rw [hasJointDerivAt_iff] at hx_deriv
        have hball_lt : ∀ᶠ h in 𝓝[>] (0 : ℝ),
            ‖jointIncrement f x (x + fun _ ↦ h) / h ^ (m + 1)‖ < r :=
          hx_deriv.norm.eventually (Iio_mem_nhds (by simpa using hr_pos))
        obtain ⟨h, hlt, hh_mem⟩ := (hball_lt.and (Ioo_mem_nhdsGT (lt_min ht hρ))).exists
        have hh_lt_ρ : h < ρ := hh_mem.2.trans_le (min_le_right _ _)
        refine ⟨h, ⟨hh_mem.1, hh_mem.2.trans_le (min_le_left _ _)⟩, ?_, ?_⟩
        · exact (quadrant_Icc_subset_ball x (fun _ ↦ true) hh_mem.1 hh_lt_ρ).trans hball
        · have hpow : 0 < h ^ (m + 1) := pow_pos hh_mem.1 (m + 1)
          rwa [Real.norm_eq_abs, abs_div, abs_of_pos hpow, div_lt_iff₀ hpow] at hlt
      obtain ⟨M, x, h, _, hh_pos, hQ_sub, hP_res, hQ_disj, hQ_sum, hS_tail⟩ :=
        exists_finset_disjoint_quadrantCube_covering hint_lt (fun _ ↦ true) P hP (half_pos hδ₀)
      simp only [quadrantLower_true, quadrantUpper_true] at hQ_sub hQ_disj hS_tail
      let I : BoxIntegral.Box (Fin (m + 1)) := ⟨a, b, hab_lt⟩
      let B : Fin M → BoxIntegral.Box (Fin (m + 1)) := fun k ↦
        ⟨x k, x k + fun _ ↦ h k, fun i ↦ by rw [Pi.add_apply]; linarith [hh_pos k]⟩
      have hB_le : ∀ k, B k ≤ I := fun k ↦
        BoxIntegral.Box.le_iff_Icc.mpr ((hQ_sub k).trans interior_subset)
      have hB_disj : Pairwise (Disjoint on fun k ↦ (B k : Set (Fin (m + 1) → ℝ))) :=
        fun k₁ k₂ hne ↦ (hQ_disj hne).mono BoxIntegral.Box.coe_subset_Icc
          BoxIntegral.Box.coe_subset_Icc
      have hB_inj : Function.Injective B := fun k₁ k₂ heq ↦ by_contra fun hne ↦ by
        have hd := hB_disj hne; rw [Function.onFun, heq] at hd
        exact (B k₂).coe_ne_empty (disjoint_self.mp hd)
      let π : BoxIntegral.Prepartition I :=
        { boxes := Finset.univ.image B
          le_of_mem' := fun J hJ ↦ by
            rcases Finset.mem_image.mp hJ with ⟨k, _, rfl⟩
            exact hB_le k
          pairwiseDisjoint := fun J₁ h₁ J₂ h₂ hne ↦ by
            rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
            rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
            exact hB_disj (fun h ↦ hne (congrArg B h)) }
      have hpre_eq := sum_jointIncrement_prepartition_add_compl f π
      have hπ_sum : ∑ J ∈ π.boxes, jointIncrement f J.lower J.upper =
          ∑ k : Fin M, jointIncrement f (x k) (x k + fun _ ↦ h k) := by
        change ∑ J ∈ Finset.univ.image B, jointIncrement f J.lower J.upper = _
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hB_inj h)]
      have htri : |jointIncrement f a b| ≤
          (∑ k : Fin M, |jointIncrement f (x k) (x k + fun _ ↦ h k)|) +
            ∑ J ∈ π.compl.boxes, |jointIncrement f J.lower J.upper| := by
        rw [← hpre_eq, hπ_sum]
        exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (Finset.abs_sum_le_sum_abs _ _))
      have hpart₁ : ∑ k : Fin M, |jointIncrement f (x k) (x k + fun _ ↦ h k)| < ε₀ := by
        have hsum_le : ∑ k : Fin M, |jointIncrement f (x k) (x k + fun _ ↦ h k)| ≤
            r * ∑ k : Fin M, h k ^ (m + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ (hP_res k).le
        have hvol_le : ∑ k : Fin M, h k ^ (m + 1) ≤ volume.real (interior (Icc a b)) := hQ_sum
        have hint_real_le : volume.real (interior (Icc a b)) ≤ volume.real (Icc a b) :=
          measureReal_mono interior_subset (volume_Icc_lt_top' a b).ne
        have hr_bound : r * volume.real (Icc a b) < ε₀ := by
          dsimp only [r]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have hnn : 0 ≤ volume.real (Icc a b) := measureReal_nonneg
          nlinarith
        have hvol_real_mul :=
          mul_le_mul_of_nonneg_left (hvol_le.trans hint_real_le) hr_pos.le
        exact (hsum_le.trans hvol_real_mul).trans_lt hr_bound
      let K := π.compl.boxes.card
      let eK : Fin K ≃ π.compl.boxes := (π.compl.boxes.equivFin).symm
      let cK : Fin K → Fin (m + 1) → ℝ := fun j ↦ (eK j).1.lower
      let dK : Fin K → Fin (m + 1) → ℝ := fun j ↦ (eK j).1.upper
      have hcKdK : ∀ j, cK j ≤ dK j := fun j ↦ (eK j).1.lower_le_upper
      have hK_sub : ∀ j, Icc (cK j) (dK j) ⊆ Icc a b := fun j ↦
        BoxIntegral.Box.le_iff_Icc.mp (π.compl.le_of_mem (eK j).2)
      have hK_disj : Pairwise (Disjoint on fun j ↦ interior (Icc (cK j) (dK j))) := by
        intro j₁ j₂ hne
        have hbox_ne : (eK j₁).1 ≠ (eK j₂).1 := fun h ↦ hne (eK.injective (Subtype.ext h))
        have hdisj_box := π.compl.disjoint_coe_of_mem (eK j₁).2 (eK j₂).2 hbox_ne
        have hint_sub : ∀ j,
            interior (Icc (cK j) (dK j)) ⊆ ((eK j).1 : Set (Fin (m + 1) → ℝ)) := by
          intro j y hy
          rw [← pi_univ_Icc, interior_pi_set Set.finite_univ] at hy
          intro i
          have hyi := hy i trivial
          dsimp only at hyi
          rw [interior_Icc] at hyi
          exact Ioo_subset_Ioc_self hyi
        exact hdisj_box.mono (hint_sub j₁) (hint_sub j₂)
      have hK_vol : ∑ j : Fin K, volume.real (Icc (cK j) (dK j)) < δ₀ := by
        rw [← measureReal_iUnion_Icc_eq_sum cK dK hK_disj]
        have hunion_int_sub :
            (⋃ j : Fin K, interior (Icc (cK j) (dK j))) ⊆
              (Icc a b \ S) ∪ (S \ ⋃ k : Fin M, interior (Icc (x k) (x k + fun _ ↦ h k))) := by
          intro y hy
          rcases mem_iUnion.mp hy with ⟨j, hyj⟩
          have hyj_box : y ∈ ((eK j).1 : Set (Fin (m + 1) → ℝ)) := by
            rw [← pi_univ_Icc, interior_pi_set Set.finite_univ] at hyj
            intro i
            have hyi := hyj i trivial
            dsimp only at hyi
            rw [interior_Icc] at hyi
            exact Ioo_subset_Ioc_self hyi
          have hy_compl : y ∈ π.compl.iUnion :=
            Set.mem_iUnion.mpr ⟨(eK j).1, Set.mem_iUnion.mpr ⟨(eK j).2, hyj_box⟩⟩
          have hy_not_π : y ∉ π.iUnion := by
            rw [π.iUnion_compl] at hy_compl
            exact hy_compl.2
          by_cases hyS : y ∈ S
          · right
            refine ⟨hyS, fun hy_int ↦ ?_⟩
            rcases mem_iUnion.mp hy_int with ⟨k, hyk⟩
            apply hy_not_π
            refine Set.mem_iUnion.mpr ⟨B k, Set.mem_iUnion.mpr
              ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩⟩
            rw [← pi_univ_Icc, interior_pi_set Set.finite_univ] at hyk
            intro i
            have hyki := hyk i trivial
            dsimp only at hyki
            rw [interior_Icc] at hyki
            exact Ioo_subset_Ioc_self hyki
          · exact Or.inl ⟨hK_sub j (interior_subset hyj), hyS⟩
        have hvol_union :
            volume (⋃ j : Fin K, Icc (cK j) (dK j)) ≤ ENNReal.ofReal (δ₀ / 2) := by
          have hvol_eq_int : volume (⋃ j : Fin K, Icc (cK j) (dK j)) =
              volume (⋃ j : Fin K, interior (Icc (cK j) (dK j))) := by
            rw [measure_iUnion_Icc_eq_sum cK dK hK_disj,
              measure_iUnion hK_disj (fun _ ↦ measurableSet_interior), tsum_fintype]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine le_antisymm ?_ (measure_mono interior_subset)
            have hsub_u : Icc (cK j) (dK j) ⊆
                interior (Icc (cK j) (dK j)) ∪
                  (Icc (cK j) (dK j) \ interior (Icc (cK j) (dK j))) := by
              intro y hy
              by_cases h_in : y ∈ interior (Icc (cK j) (dK j))
              · exact Or.inl h_in
              · exact Or.inr ⟨hy, h_in⟩
            calc
              volume (Icc (cK j) (dK j))
                  ≤ volume (interior (Icc (cK j) (dK j)) ∪
                      (Icc (cK j) (dK j) \ interior (Icc (cK j) (dK j)))) := measure_mono hsub_u
              _ ≤ volume (interior (Icc (cK j) (dK j))) +
                    volume (Icc (cK j) (dK j) \ interior (Icc (cK j) (dK j))) :=
                  measure_union_le _ _
              _ = volume (interior (Icc (cK j) (dK j))) := by
                  rw [volume_Icc_sdiff_interior, add_zero]
          rw [hvol_eq_int]
          calc
            volume (⋃ j : Fin K, interior (Icc (cK j) (dK j)))
                ≤ volume ((Icc a b \ S) ∪
                    (S \ ⋃ k : Fin M, interior (Icc (x k) (x k + fun _ ↦ h k)))) :=
                measure_mono hunion_int_sub
            _ ≤ volume (Icc a b \ S) +
                  volume (S \ ⋃ k : Fin M, interior (Icc (x k) (x k + fun _ ↦ h k))) :=
                measure_union_le _ _
            _ ≤ 0 + ENNReal.ofReal (δ₀ / 2) := add_le_add hIcc_diff_S.le hS_tail
            _ = ENNReal.ofReal (δ₀ / 2) := zero_add _
        have hvol_real_le : volume.real (⋃ j : Fin K, Icc (cK j) (dK j)) ≤ δ₀ / 2 := by
          rw [measureReal_def]
          calc
            (volume (⋃ j : Fin K, Icc (cK j) (dK j))).toReal
                ≤ (ENNReal.ofReal (δ₀ / 2)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_union
            _ = δ₀ / 2 := ENNReal.toReal_ofReal (half_pos hδ₀).le
        exact hvol_real_le.trans_lt (half_lt_self hδ₀)
      have hpart₂_raw := hspec K cK dK hcKdK hK_sub hK_disj hK_vol
      have hpart₂ : ∑ J ∈ π.compl.boxes, |jointIncrement f J.lower J.upper| < ε₀ := by
        have hsum_eq : ∑ J ∈ π.compl.boxes, |jointIncrement f J.lower J.upper| =
            ∑ j : Fin K, |jointIncrement f (cK j) (dK j)| := by
          rw [← Finset.sum_attach π.compl.boxes (fun J ↦ |jointIncrement f J.lower J.upper|)]
          exact (Fintype.sum_equiv eK _ _ fun _ ↦ rfl).symm
        rwa [hsum_eq]
      have hcontra : |jointIncrement f a b| < 2 * ε₀ := by linarith
      dsimp only [ε₀] at hcontra
      linarith
  · push Not at hab_lt
    rcases hab_lt with ⟨i₀, hi₀⟩
    exact jointIncrement_eq_zero_of_eq f (le_antisymm (hab i₀) hi₀)

/-- **Fundamental Theorem of Calculus**: if `f` is jointly absolutely continuous on `Icc a b`
(`a ≤ b`), then `∫ x in Icc a b, jointDeriv f x = jointIncrement f a b`. -/
theorem IsJointAbsContinuousOn.integral_jointDeriv_eq {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IsJointAbsContinuousOn f a b) (hab : a ≤ b) :
    ∫ x in Icc a b, jointDeriv f x = jointIncrement f a b := by
  have hbv : IsJointBVOn f a b := hf.isJointBVOn
  have hint : IntegrableOn (jointDeriv f) (Icc a b) volume := hbv.integrableOn_jointDeriv
  let G : (Fin n → ℝ) → ℝ := fun y ↦ ∫ u in Icc a y, jointDeriv f u
  have hG_ac : IsJointAbsContinuousOn G a b := isJointAbsContinuousOn_setIntegral_Icc hint
  have hdiff_ac : IsJointAbsContinuousOn (f - G) a b := hf.sub hG_ac
  have hdiff_zero : ∀ᵐ x ∂(volume.restrict (Icc a b)), jointDeriv (f - G) x = 0 := by
    filter_upwards [hbv.ae_jointDifferentiableAt, ae_hasJointDerivAt_integral hint]
      with x hfx hGx
    exact (hfx.hasJointDerivAt.sub hGx).jointDeriv_eq.trans (sub_self _)
  have hinc_zero : jointIncrement (f - G) a b = 0 :=
    hdiff_ac.jointIncrement_eq_zero_of_ae_jointDeriv_eq_zero hab hdiff_zero
  rw [jointIncrement_sub, sub_eq_zero] at hinc_zero
  have hGb : jointIncrement G a b = ∫ x in Icc a b, jointDeriv f x :=
    jointIncrement_setIntegral_Icc_of_integrableOn hint (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab
  rw [hinc_zero, hGb]

end FundamentalTheorem

end Papers.arxiv_2505_01300
