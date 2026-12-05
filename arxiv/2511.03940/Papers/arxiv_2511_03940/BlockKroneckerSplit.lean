module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2511_03940.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Coordinate Splitting and Kronecker-Sum Floquet Matrix Decomposition (`arXiv:2511.03940`)

This module provides the `(d - 1, 1)` coordinate-split combinatorics, fundamental-domain
product equivalence `splitOneDimFundDomEquiv`, and Kronecker-sum matrix identity
`floquetMatrix_reindex_kroneckerSum` used by `OneDimComplement.lean` for `Theorem \ref{theoliucpam}`
(II).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix

variable {d : ℕ} {q : Fin d → ℕ}

lemma card_sdiff_eq_one_of_injective_sub {bm : ℕ} {idx : Fin bm → Fin d}
    (hidx : Function.Injective idx) (hm : d - bm = 1) (hbm_lt : bm < d) :
    ∃ s₀ : Fin d, Finset.univ \ Finset.univ.image idx = {s₀} := by
  refine Finset.card_eq_one.mp ?_
  rw [Finset.card_sdiff]
  have hinter : (Finset.univ.image idx ∩ Finset.univ).card = bm := by
    rw [Finset.inter_univ, Finset.card_image_of_injective _ hidx, Finset.card_univ,
      Fintype.card_fin]
  have huniv : (Finset.univ : Finset (Fin d)).card = d := by simp
  omega

lemma blockIndex_sub_one_dim_decomp {r : ℕ} {b : Fin r → ℕ} (hb : ∑ j, b j = d)
    (hb_pos : ∀ j, 1 ≤ b j) (_hr : 2 ≤ r) {m : Fin r} (hm : d - b m = 1) {s₀ : Fin d}
    (hs₀ : Finset.univ \ Finset.univ.image (blockIndex hb m) = {s₀}) :
    ∃ j₀ : Fin r, j₀ ≠ m ∧ Finset.univ.erase m = {j₀} ∧ b j₀ = 1 ∧
      ∀ i : Fin (b j₀), blockIndex hb j₀ i = s₀ := by
  have hs₀_not : s₀ ∉ Finset.univ.image (blockIndex hb m) := by
    have hmem : s₀ ∈ Finset.univ \ Finset.univ.image (blockIndex hb m) := by rw [hs₀]; simp
    exact (Finset.mem_sdiff.mp hmem).2
  obtain ⟨j₀, k₀, hj₀k₀⟩ := blockIndex_surjective hb s₀
  have hj₀m : j₀ ≠ m := by
    intro h; subst h
    exact hs₀_not (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _, hj₀k₀⟩)
  have hbm_le : b m + b j₀ ≤ d := by
    rw [← hb, ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ m),
      ← Finset.add_sum_erase (Finset.univ.erase m) b
        (Finset.mem_erase.mpr ⟨hj₀m, Finset.mem_univ _⟩)]
    omega
  have hbj₀ : b j₀ = 1 := by have := hb_pos j₀; omega
  have herase : Finset.univ.erase m = {j₀} := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    refine ⟨fun hjm ↦ ?_, fun h ↦ h ▸ hj₀m⟩
    by_contra hjj₀
    have hle : b m + b j₀ + b j ≤ d := by
      rw [← hb, ← Finset.add_sum_erase Finset.univ b (Finset.mem_univ m),
        ← Finset.add_sum_erase (Finset.univ.erase m) b
          (Finset.mem_erase.mpr ⟨hj₀m, Finset.mem_univ _⟩),
        ← Finset.add_sum_erase ((Finset.univ.erase m).erase j₀) b
          (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩⟩)]
      omega
    have := hb_pos j; omega
  refine ⟨j₀, hj₀m, herase, hbj₀, fun i ↦ ?_⟩
  have hik : i = k₀ := Fin.ext (by have := i.isLt; have := k₀.isLt; omega)
  rw [hik, hj₀k₀]

/-- Equivalence splitting `FundDom q` into `(bm, 1)` block fundamental domains when `s₀` is the
unique complement coordinate outside `idx`. -/
noncomputable def splitOneDimFundDomEquiv
    {bm : ℕ} {idx : Fin bm → Fin d} (hidx : Function.Injective idx)
    (q : Fin d → ℕ) {s₀ : Fin d} (hs₀ : Finset.univ \ Finset.univ.image idx = {s₀}) :
    FundDom q ≃ FundDom (fun a ↦ q (idx a)) × FundDom (fun _ : Fin 1 ↦ q s₀) := by
  classical
  have hs₀_not : s₀ ∉ Finset.univ.image idx := by
    have hmem : s₀ ∈ Finset.univ \ Finset.univ.image idx := by rw [hs₀]; simp
    exact (Finset.mem_sdiff.mp hmem).2
  have hnot_eq_s₀ : ∀ {j : Fin d}, ¬ (∃ a : Fin bm, idx a = j) → j = s₀ := by
    intro j hj
    have hj' : j ∉ Finset.univ.image idx := fun hm ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp hm
      hj ⟨a, ha⟩
    have hj_sdiff : j ∈ Finset.univ \ Finset.univ.image idx :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'⟩
    rw [hs₀, Finset.mem_singleton] at hj_sdiff
    exact hj_sdiff
  exact
    { toFun := fun n ↦ (fun a ↦ n (idx a), fun _ ↦ n s₀)
      invFun := fun p j ↦
        if hj : ∃ a : Fin bm, idx a = j then
          Fin.cast (congrArg q (Classical.choose_spec hj)) (p.1 (Classical.choose hj))
        else
          Fin.cast (congrArg q (hnot_eq_s₀ hj).symm) (p.2 0)
      left_inv := fun n ↦ funext fun j ↦ Fin.ext <| by
        dsimp only; split_ifs with hj
        · rw [Fin.val_cast, Classical.choose_spec hj]
        · rw [Fin.val_cast, hnot_eq_s₀ hj]
      right_inv := fun p ↦ Prod.ext
        (funext fun a ↦ Fin.ext <| by
          dsimp only
          have hex : ∃ a' : Fin bm, idx a' = idx a := ⟨a, rfl⟩
          rw [dite_eq_left hex, Fin.val_cast, hidx (Classical.choose_spec hex)])
        (funext fun i ↦ Fin.ext <| by
          rw [Fin.fin_one_eq_zero i]
          dsimp only
          have hno : ¬ ∃ a : Fin bm, idx a = s₀ := fun ⟨a, ha⟩ ↦
            hs₀_not (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          rw [dite_eq_right hno, Fin.val_cast]) }

lemma splitOneDimFundDomEquiv_symm_idx
    {bm : ℕ} {idx : Fin bm → Fin d} (hidx : Function.Injective idx)
    (q : Fin d → ℕ) {s₀ : Fin d} (hs₀ : Finset.univ \ Finset.univ.image idx = {s₀})
    (p : FundDom (fun a ↦ q (idx a)) × FundDom (fun _ : Fin 1 ↦ q s₀)) (a : Fin bm) :
    (splitOneDimFundDomEquiv hidx q hs₀).symm p (idx a) = p.1 a :=
  congrFun (congrArg Prod.fst ((splitOneDimFundDomEquiv hidx q hs₀).apply_symm_apply p)) a

lemma splitOneDimFundDomEquiv_symm_s₀
    {bm : ℕ} {idx : Fin bm → Fin d} (hidx : Function.Injective idx)
    (q : Fin d → ℕ) {s₀ : Fin d} (hs₀ : Finset.univ \ Finset.univ.image idx = {s₀})
    (p : FundDom (fun a ↦ q (idx a)) × FundDom (fun _ : Fin 1 ↦ q s₀)) :
    (splitOneDimFundDomEquiv hidx q hs₀).symm p s₀ = p.2 0 :=
  congrFun (congrArg Prod.snd ((splitOneDimFundDomEquiv hidx q hs₀).apply_symm_apply p)) 0

lemma floquetMatrix_reindex_kroneckerSum
    {bm : ℕ} {idx : Fin bm → Fin d} (hidx : Function.Injective idx)
    (hq : ∀ j, 0 < q j) (V : (Fin d → ℤ) → ℂ) (lam : ℂ) {s₀ : Fin d}
    (hs₀ : Finset.univ \ Finset.univ.image idx = {s₀})
    (Vm : (Fin bm → ℤ) → ℂ) (W : (Fin 1 → ℤ) → ℂ) (c₀ : ℂ)
    (hV_decomp : ∀ n : Fin d → ℤ,
      V n - lam = Vm (fun a ↦ n (idx a)) + W (fun _ ↦ n s₀) + c₀)
    (z : Fin d → ℂ) :
    let qm : Fin bm → ℕ := fun a ↦ q (idx a)
    let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx a)
    let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
    let hq1 : ∀ a, 0 < q1 a := fun _ ↦ hq s₀
    let eFD := splitOneDimFundDomEquiv hidx q hs₀
    (floquetMatrix hq V z - lam • (1 : Matrix (FundDom q) (FundDom q) ℂ)).reindex eFD eFD =
      Matrix.kroneckerSum
        (floquetMatrix hqm Vm (fun a ↦ z (idx a)))
        (floquetMatrix hq1 W ![z s₀] + c₀ • (1 : Matrix (FundDom q1) (FundDom q1) ℂ)) := by
  classical
  dsimp only
  let qm : Fin bm → ℕ := fun a ↦ q (idx a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  let hq1 : ∀ a, 0 < q1 a := fun _ ↦ hq s₀
  let eFD := splitOneDimFundDomEquiv hidx q hs₀
  have hs₀_not : s₀ ∉ Finset.univ.image idx := by
    have hmem : s₀ ∈ Finset.univ \ Finset.univ.image idx := by rw [hs₀]; simp
    exact (Finset.mem_sdiff.mp hmem).2
  have heFD_idx : ∀ p a, eFD.symm p (idx a) = p.1 a :=
    splitOneDimFundDomEquiv_symm_idx hidx q hs₀
  have heFD_s₀ : ∀ p, eFD.symm p s₀ = p.2 0 :=
    splitOneDimFundDomEquiv_symm_s₀ hidx q hs₀
  have hshift_fwd_idx : ∀ (um vm : FundDom qm) (u1 v1 : FundDom q1) (a : Fin bm),
      (eFD.symm (vm, v1) = fundDomShiftFwd hq (idx a) (eFD.symm (um, u1))) ↔
        (u1 = v1 ∧ vm = fundDomShiftFwd hqm a um) := by
    intro um vm u1 v1 a
    constructor
    · intro h
      have hs : u1 = v1 := funext fun i ↦ by
        rw [Fin.fin_one_eq_zero i]
        have h' := congrFun h s₀
        have hne : s₀ ≠ idx a := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_s₀, fundDomShiftFwd_apply_ne hq hne, heFD_s₀] at h'
        exact h'.symm
      refine ⟨hs, funext fun b ↦ ?_⟩
      have h' := congrFun h (idx b)
      by_cases hba : b = a
      · subst hba
        ext; have hval := congrArg Fin.val h'
        rw [heFD_idx, fundDomShiftFwd_apply_self, heFD_idx] at hval
        dsimp only at hval
        rw [fundDomShiftFwd_apply_self]
        exact hval
      · have hne : idx b ≠ idx a := fun heq ↦ hba (hidx heq)
        rw [heFD_idx, fundDomShiftFwd_apply_ne hq hne, heFD_idx] at h'
        dsimp only at h'
        rw [fundDomShiftFwd_apply_ne hqm hba]
        exact h'
    · rintro ⟨rfl, rfl⟩
      ext j
      by_cases hj : j ∈ Finset.univ.image idx
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
        by_cases hba : b = a
        · subst hba
          rw [heFD_idx, fundDomShiftFwd_apply_self, fundDomShiftFwd_apply_self, heFD_idx]
        · have hne : idx b ≠ idx a := fun heq ↦ hba (hidx heq)
          rw [heFD_idx, fundDomShiftFwd_apply_ne hq hne, heFD_idx]
          dsimp only
          rw [fundDomShiftFwd_apply_ne hqm hba]
      · have hj_eq : j = s₀ := by
          have hj_sdiff : j ∈ Finset.univ \ Finset.univ.image idx :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hs₀, Finset.mem_singleton] at hj_sdiff; exact hj_sdiff
        subst hj_eq
        have hne : j ≠ idx a := fun heq ↦
          hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq.symm⟩)
        rw [heFD_s₀, fundDomShiftFwd_apply_ne hq hne, heFD_s₀]
  have hshift_bwd_idx : ∀ (um vm : FundDom qm) (u1 v1 : FundDom q1) (a : Fin bm),
      (eFD.symm (vm, v1) = fundDomShiftBwd hq (idx a) (eFD.symm (um, u1))) ↔
        (u1 = v1 ∧ vm = fundDomShiftBwd hqm a um) := by
    intro um vm u1 v1 a
    constructor
    · intro h
      have hs : u1 = v1 := funext fun i ↦ by
        rw [Fin.fin_one_eq_zero i]
        have h' := congrFun h s₀
        have hne : s₀ ≠ idx a := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_s₀, fundDomShiftBwd_apply_ne hq hne, heFD_s₀] at h'
        exact h'.symm
      refine ⟨hs, funext fun b ↦ ?_⟩
      have h' := congrFun h (idx b)
      by_cases hba : b = a
      · subst hba
        ext; have hval := congrArg Fin.val h'
        rw [heFD_idx, fundDomShiftBwd_apply_self, heFD_idx] at hval
        dsimp only at hval
        rw [fundDomShiftBwd_apply_self]
        exact hval
      · have hne : idx b ≠ idx a := fun heq ↦ hba (hidx heq)
        rw [heFD_idx, fundDomShiftBwd_apply_ne hq hne, heFD_idx] at h'
        dsimp only at h'
        rw [fundDomShiftBwd_apply_ne hqm hba]
        exact h'
    · rintro ⟨rfl, rfl⟩
      ext j
      by_cases hj : j ∈ Finset.univ.image idx
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
        by_cases hba : b = a
        · subst hba
          rw [heFD_idx, fundDomShiftBwd_apply_self, fundDomShiftBwd_apply_self, heFD_idx]
        · have hne : idx b ≠ idx a := fun heq ↦ hba (hidx heq)
          rw [heFD_idx, fundDomShiftBwd_apply_ne hq hne, heFD_idx]
          dsimp only
          rw [fundDomShiftBwd_apply_ne hqm hba]
      · have hj_eq : j = s₀ := by
          have hj_sdiff : j ∈ Finset.univ \ Finset.univ.image idx :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hs₀, Finset.mem_singleton] at hj_sdiff; exact hj_sdiff
        subst hj_eq
        have hne : j ≠ idx a := fun heq ↦
          hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, heq.symm⟩)
        rw [heFD_s₀, fundDomShiftBwd_apply_ne hq hne, heFD_s₀]
  have hshift_fwd_s₀ : ∀ (um vm : FundDom qm) (u1 v1 : FundDom q1),
      (eFD.symm (vm, v1) = fundDomShiftFwd hq s₀ (eFD.symm (um, u1))) ↔
        (um = vm ∧ v1 = fundDomShiftFwd hq1 0 u1) := by
    intro um vm u1 v1
    constructor
    · intro h
      have hm : um = vm := funext fun a ↦ by
        have h' := congrFun h (idx a)
        have hne : idx a ≠ s₀ := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_idx, fundDomShiftFwd_apply_ne hq hne, heFD_idx] at h'
        exact h'.symm
      refine ⟨hm, funext fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]
      have h' := congrFun h s₀
      ext; have hval := congrArg Fin.val h'
      rw [heFD_s₀, fundDomShiftFwd_apply_self, heFD_s₀] at hval
      dsimp only at hval
      rw [fundDomShiftFwd_apply_self]
      exact hval
    · rintro ⟨rfl, rfl⟩
      ext j
      by_cases hj : j ∈ Finset.univ.image idx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have hne : idx a ≠ s₀ := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_idx, fundDomShiftFwd_apply_ne hq hne, heFD_idx]
      · have hj_eq : j = s₀ := by
          have hj_sdiff : j ∈ Finset.univ \ Finset.univ.image idx :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hs₀, Finset.mem_singleton] at hj_sdiff; exact hj_sdiff
        subst hj_eq
        rw [heFD_s₀, fundDomShiftFwd_apply_self, fundDomShiftFwd_apply_self, heFD_s₀]
  have hshift_bwd_s₀ : ∀ (um vm : FundDom qm) (u1 v1 : FundDom q1),
      (eFD.symm (vm, v1) = fundDomShiftBwd hq s₀ (eFD.symm (um, u1))) ↔
        (um = vm ∧ v1 = fundDomShiftBwd hq1 0 u1) := by
    intro um vm u1 v1
    constructor
    · intro h
      have hm : um = vm := funext fun a ↦ by
        have h' := congrFun h (idx a)
        have hne : idx a ≠ s₀ := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_idx, fundDomShiftBwd_apply_ne hq hne, heFD_idx] at h'
        exact h'.symm
      refine ⟨hm, funext fun i ↦ ?_⟩
      rw [Fin.fin_one_eq_zero i]
      have h' := congrFun h s₀
      ext; have hval := congrArg Fin.val h'
      rw [heFD_s₀, fundDomShiftBwd_apply_self, heFD_s₀] at hval
      dsimp only at hval
      rw [fundDomShiftBwd_apply_self]
      exact hval
    · rintro ⟨rfl, rfl⟩
      ext j
      by_cases hj : j ∈ Finset.univ.image idx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have hne : idx a ≠ s₀ := fun heq ↦
          hs₀_not (heq ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        rw [heFD_idx, fundDomShiftBwd_apply_ne hq hne, heFD_idx]
      · have hj_eq : j = s₀ := by
          have hj_sdiff : j ∈ Finset.univ \ Finset.univ.image idx :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
          rw [hs₀, Finset.mem_singleton] at hj_sdiff; exact hj_sdiff
        subst hj_eq
        rw [heFD_s₀, fundDomShiftBwd_apply_self, fundDomShiftBwd_apply_self, heFD_s₀]
  ext ⟨um, u1⟩ ⟨vm, v1⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, floquetMatrix_apply, kroneckerSum_apply, Matrix.add_apply, Fin.sum_univ_one]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have herase_eq : Finset.univ.erase s₀ = Finset.univ.image idx := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    have hsdiff : j ∈ ({s₀} : Finset (Fin d)) ↔ j ∈ Finset.univ \ Finset.univ.image idx := by
      rw [hs₀]
    simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, true_and] at hsdiff
    exact ⟨fun hne ↦ by by_contra hno; exact hne (hsdiff.mpr hno),
      fun hex heq ↦ hs₀_not (heq ▸ Finset.mem_image.mpr
        ⟨hex.choose, Finset.mem_univ _, hex.choose_spec⟩)⟩
  rw [herase_eq, Finset.sum_image (fun _ _ _ _ h ↦ hidx h)]
  have hs_sum :
      (∑ a : Fin bm,
        ((if eFD.symm (vm, v1) = fundDomShiftFwd hq (idx a) (eFD.symm (um, u1)) then
            if (eFD.symm (um, u1) (idx a) : ℕ) + 1 = q (idx a) then z (idx a) else 1 else 0) +
         (if eFD.symm (vm, v1) = fundDomShiftBwd hq (idx a) (eFD.symm (um, u1)) then
            if (eFD.symm (um, u1) (idx a) : ℕ) = 0 then (z (idx a))⁻¹ else 1 else 0))) =
      if u1 = v1 then ∑ a : Fin bm,
        ((if vm = fundDomShiftFwd hqm a um then
            if (um a : ℕ) + 1 = qm a then z (idx a) else 1 else 0) +
         (if vm = fundDomShiftBwd hqm a um then
            if (um a : ℕ) = 0 then (z (idx a))⁻¹ else 1 else 0)) else 0 := by
    by_cases hu : u1 = v1
    · rw [ite_eq_left hu]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [hshift_fwd_idx um vm u1 v1 a, hshift_bwd_idx um vm u1 v1 a, hu, true_and, heFD_idx]
      rfl
    · rw [ite_eq_right hu]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp only [hshift_fwd_idx um vm u1 v1 a, hshift_bwd_idx um vm u1 v1 a, hu, false_and,
        ↓reduceIte, add_zero]
  have hs₀_term :
      ((if eFD.symm (vm, v1) = fundDomShiftFwd hq s₀ (eFD.symm (um, u1)) then
          if (eFD.symm (um, u1) s₀ : ℕ) + 1 = q s₀ then z s₀ else 1 else 0) +
       (if eFD.symm (vm, v1) = fundDomShiftBwd hq s₀ (eFD.symm (um, u1)) then
          if (eFD.symm (um, u1) s₀ : ℕ) = 0 then (z s₀)⁻¹ else 1 else 0)) =
      if um = vm then
        ((if v1 = fundDomShiftFwd hq1 0 u1 then
            if (u1 0 : ℕ) + 1 = q1 0 then ![z s₀] 0 else 1 else 0) +
         (if v1 = fundDomShiftBwd hq1 0 u1 then
            if (u1 0 : ℕ) = 0 then (![z s₀] 0)⁻¹ else 1 else 0))
      else 0 := by
    simp_rw [hshift_fwd_s₀, hshift_bwd_s₀]
    by_cases hm : um = vm
    · rw [ite_eq_left hm]
      simp [hm, heFD_s₀, q1]
    · rw [ite_eq_right hm]
      simp [hm]
  rw [hs_sum, hs₀_term]
  have hdec := hV_decomp (fundDomToInt (eFD.symm (um, u1)))
  have hfun_m :
      (fun a : Fin bm ↦ fundDomToInt (eFD.symm (um, u1)) (idx a)) = fundDomToInt um := by
    ext a; simp [fundDomToInt_apply, heFD_idx]
  have hfun_1 : (fun _ : Fin 1 ↦ fundDomToInt (eFD.symm (um, u1)) s₀) = fundDomToInt u1 := by
    ext i; rw [Fin.fin_one_eq_zero i]; simp [fundDomToInt_apply, heFD_s₀]
  rw [hfun_m, hfun_1] at hdec
  dsimp only [qm, hqm, q1, hq1]
  by_cases hm : um = vm <;> by_cases hu : u1 = v1
  · subst hm hu
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    linear_combination hdec
  · simp [hm, hu]
  · simp [hm, hu]
  · simp [hm, hu]

lemma isLatticePeriodic_twoBlock_split {bm : ℕ} {idx : Fin bm → Fin d}
    (hidx : Function.Injective idx) {s₀ : Fin d} (hs₀_not : s₀ ∉ Finset.univ.image idx)
    {U : (Fin d → ℤ) → ℂ} {Um : (Fin bm → ℤ) → ℂ} {W : (Fin 1 → ℤ) → ℂ}
    (hU : IsLatticePeriodic q U)
    (hU_sep : ∀ n : Fin d → ℤ, U n = Um (fun a ↦ n (idx a)) + W (fun _ ↦ n s₀)) :
    IsLatticePeriodic (fun a ↦ q (idx a)) Um ∧ IsLatticePeriodic (fun _ : Fin 1 ↦ q s₀) W := by
  classical
  let qm : Fin bm → ℕ := fun a ↦ q (idx a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  rw [isLatticePeriodic_def] at hU
  rw [isLatticePeriodic_def, isLatticePeriodic_def]
  have hs₀_ne : ∀ a : Fin bm, idx a ≠ s₀ := fun a h ↦
    hs₀_not (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  refine ⟨fun x a ↦ ?_, fun y i ↦ ?_⟩
  · let n : Fin d → ℤ := fun j ↦
      if hj : ∃ b : Fin bm, idx b = j then x (Classical.choose hj) else 0
    have hn_idx : ∀ b : Fin bm, n (idx b) = x b := fun b ↦ by
      have hex : ∃ b' : Fin bm, idx b' = idx b := ⟨b, rfl⟩
      simp [n, hex, hidx (Classical.choose_spec hex)]
    have hn_s₀ : n s₀ = 0 := by
      have hno : ¬ ∃ b : Fin bm, idx b = s₀ := fun ⟨b, hb'⟩ ↦ hs₀_ne b hb'
      simp [n, hno]
    have hU_eq := hU n (idx a)
    rw [hU_sep, hU_sep] at hU_eq
    have hm1 :
        (fun b : Fin bm ↦ (n + (Pi.single (idx a) (q (idx a) : ℤ) : Fin d → ℤ)) (idx b)) =
        x + Pi.single a (qm a : ℤ) := by
      ext b; simp only [Pi.add_apply, hn_idx]
      by_cases hba : b = a
      · subst hba; simp [qm]
      · simp [Pi.single_eq_of_ne (fun h ↦ hba (hidx h)), Pi.single_eq_of_ne hba]
    have hm2 :
        (fun _ : Fin 1 ↦ (n + (Pi.single (idx a) (q (idx a) : ℤ) : Fin d → ℤ)) s₀) =
        fun _ ↦ 0 := by
      ext _; simp [Pi.single_eq_of_ne (hs₀_ne a).symm, hn_s₀]
    have hm3 : (fun _ : Fin 1 ↦ n s₀) = fun _ ↦ 0 := by ext _; exact hn_s₀
    have hm4 : (fun b : Fin bm ↦ n (idx b)) = x := funext hn_idx
    rw [hm1, hm2, hm3, hm4] at hU_eq
    exact add_right_cancel hU_eq
  · rw [Fin.fin_one_eq_zero i]
    let n : Fin d → ℤ := fun j ↦ if j = s₀ then y 0 else 0
    have hn_idx : ∀ b : Fin bm, n (idx b) = 0 := fun b ↦ by simp [n, hs₀_ne b]
    have hn_s₀ : n s₀ = y 0 := by simp [n]
    have hU_eq := hU n s₀
    rw [hU_sep, hU_sep] at hU_eq
    have h1 :
        (fun b : Fin bm ↦ (n + (Pi.single s₀ (q s₀ : ℤ) : Fin d → ℤ)) (idx b)) =
        fun _ ↦ 0 := by
      ext b; simp [Pi.single_eq_of_ne (hs₀_ne b), hn_idx b]
    have h2 :
        (fun _ : Fin 1 ↦ (n + (Pi.single s₀ (q s₀ : ℤ) : Fin d → ℤ)) s₀) =
        y + Pi.single 0 (q1 0 : ℤ) := by
      ext k; rw [Fin.fin_one_eq_zero k]; simp [hn_s₀, q1]
    have h3 : (fun _ : Fin 1 ↦ n s₀) = y := by
      ext k; rw [Fin.fin_one_eq_zero k]; exact hn_s₀
    have h4 : (fun b : Fin bm ↦ n (idx b)) = fun _ ↦ 0 := funext hn_idx
    rw [h1, h2, h3, h4] at hU_eq
    exact add_left_cancel hU_eq

lemma latticeAvg_twoBlock_split {bm : ℕ} {idx : Fin bm → Fin d}
    (hidx : Function.Injective idx) (hq : ∀ j, 0 < q j) {s₀ : Fin d}
    (hs₀ : Finset.univ \ Finset.univ.image idx = {s₀})
    {U : (Fin d → ℤ) → ℂ} {Um : (Fin bm → ℤ) → ℂ} {W : (Fin 1 → ℤ) → ℂ}
    (hU_sep : ∀ n : Fin d → ℤ, U n = Um (fun a ↦ n (idx a)) + W (fun _ ↦ n s₀)) :
    latticeAvg q U =
      latticeAvg (fun a ↦ q (idx a)) Um + latticeAvg (fun _ : Fin 1 ↦ q s₀) W := by
  let qm : Fin bm → ℕ := fun a ↦ q (idx a)
  let hqm : ∀ a, 0 < qm a := fun a ↦ hq (idx a)
  let q1 : Fin 1 → ℕ := fun _ ↦ q s₀
  let hq1 : ∀ a, 0 < q1 a := fun _ ↦ hq s₀
  let eFD := splitOneDimFundDomEquiv hidx q hs₀
  have hQ : (totalPeriod q : ℂ) = (totalPeriod qm : ℂ) * (totalPeriod q1 : ℂ) := by
    have hc := Fintype.card_congr eFD
    rw [card_fundDom, Fintype.card_prod, card_fundDom, card_fundDom] at hc
    exact_mod_cast hc
  rw [latticeAvg_def, ← Equiv.sum_comp eFD.symm, Fintype.sum_prod_type]
  have hsum_eq :
      (∑ um : FundDom qm, ∑ u1 : FundDom q1, U (fundDomToInt (eFD.symm (um, u1)))) =
      (totalPeriod q1 : ℂ) * (∑ um : FundDom qm, Um (fundDomToInt um)) +
      (totalPeriod qm : ℂ) * (∑ u1 : FundDom q1, W (fundDomToInt u1)) := by
    have hterm : ∀ um u1, U (fundDomToInt (eFD.symm (um, u1))) =
        Um (fundDomToInt um) + W (fundDomToInt u1) := by
      intro um u1; rw [hU_sep]
      have h1 : (fun a ↦ fundDomToInt (eFD.symm (um, u1)) (idx a)) = fundDomToInt um := by
        ext a
        have h := splitOneDimFundDomEquiv_symm_idx hidx q hs₀ (um, u1) a
        rw [fundDomToInt_apply, fundDomToInt_apply]
        exact congrArg (fun x : Fin (qm a) ↦ ((x : ℕ) : ℤ)) h
      have h2 : (fun _ : Fin 1 ↦ fundDomToInt (eFD.symm (um, u1)) s₀) = fundDomToInt u1 := by
        ext i; rw [Fin.fin_one_eq_zero i]
        have h := splitOneDimFundDomEquiv_symm_s₀ hidx q hs₀ (um, u1)
        rw [fundDomToInt_apply, fundDomToInt_apply]
        exact congrArg (fun x : Fin (q1 0) ↦ ((x : ℕ) : ℤ)) h
      rw [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_fundDom,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_eq, hQ, mul_inv, mul_add, latticeAvg_def, latticeAvg_def]
  have hQm0 : (totalPeriod qm : ℂ) ≠ 0 := totalPeriod_ne_zero hqm
  have hQ10 : (totalPeriod q1 : ℂ) ≠ 0 := totalPeriod_ne_zero hq1
  dsimp only [qm, q1] at hQm0 hQ10 ⊢
  field_simp [hQm0, hQ10]

end Papers.arxiv_2511_03940
