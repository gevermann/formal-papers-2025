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

public import Papers.arxiv_2511_03940.SubblockFloquet

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Floquet Isospectrality of Components (`arXiv:2511.03940`)

This module formalizes `Theorem \ref{maintheorem325fer}` (lines 509–622 of `cly-Fermi-final.tex`,
component-wise Floquet isospectrality up to `Γᵣ`-periodic shifts for `(d₁, ..., d_{r-1}) ⊕ dᵣ`-
separable generalized Fermi isospectral potentials) and the corresponding component Floquet
isospectrality theorem for `(d₁, ..., dᵣ)`-separable potentials (`Theorem \ref{theoliucpam}` (II),
lines 119–120), proved under standard Lean axioms.

## Main Declarations

- `component_floquetIsospectral_of_isGenFermiIsospectral`: `Theorem \ref{maintheorem325fer}`.
- `liu_cpam_part2_of_maintheorem325fer`: `Theorem \ref{theoliucpam}` (II).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix

variable {d : ℕ} {q : Fin d → ℕ}

private def pairConcat {d₁ d₂ : ℕ} (x₁ : Fin d₁ → ℤ) (x₂ : Fin d₂ → ℤ) : Fin (d₁ + d₂) → ℤ :=
  fun k ↦ if h : (k : ℕ) < d₁ then x₁ ⟨k, h⟩ else x₂ ⟨k - d₁, by omega⟩

private lemma pairBlockIndex_injective {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 2 ≤ r)
    (m : Fin (r - 1)) :
    Function.Injective (pairBlockIndex hb hr m) := by
  intro k₁ k₂ heq
  simp only [pairBlockIndex_apply] at heq
  split_ifs at heq with h₁ h₂ h₂
  · have hsig : (⟨⟨m, by omega⟩, ⟨k₁, h₁⟩⟩ : (i : Fin r) × Fin (b i)) =
        ⟨⟨m, by omega⟩, ⟨k₂, h₂⟩⟩ := blockIndex_injective hb heq
    have hk : (⟨k₁, h₁⟩ : Fin (b ⟨m, by omega⟩)) = ⟨k₂, h₂⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    have hv := congrArg Fin.val hk; dsimp at hv; exact Fin.ext hv
  · have hsig : (⟨⟨m, by omega⟩, ⟨k₁, h₁⟩⟩ : (i : Fin r) × Fin (b i)) =
        ⟨⟨r - 1, by omega⟩, ⟨k₂ - b ⟨m, by omega⟩, by omega⟩⟩ := blockIndex_injective hb heq
    have hfst := congrArg Sigma.fst hsig
    simp only [Fin.ext_iff] at hfst; omega
  · have hsig : (⟨⟨r - 1, by omega⟩, ⟨k₁ - b ⟨m, by omega⟩, by omega⟩⟩ :
        (i : Fin r) × Fin (b i)) = ⟨⟨m, by omega⟩, ⟨k₂, h₂⟩⟩ := blockIndex_injective hb heq
    have hfst := congrArg Sigma.fst hsig
    simp only [Fin.ext_iff] at hfst; omega
  · have hsig : (⟨⟨r - 1, by omega⟩, ⟨k₁ - b ⟨m, by omega⟩, by omega⟩⟩ :
        (i : Fin r) × Fin (b i)) =
        ⟨⟨r - 1, by omega⟩, ⟨k₂ - b ⟨m, by omega⟩, by omega⟩⟩ := blockIndex_injective hb heq
    have hk : (⟨k₁ - b ⟨m, by omega⟩, by omega⟩ : Fin (b ⟨r - 1, by omega⟩)) =
        ⟨k₂ - b ⟨m, by omega⟩, by omega⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    have hv := congrArg Fin.val hk; dsimp at hv; ext; omega

private noncomputable def localBlockEquiv {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) :
    ((m : Fin r) × Fin (b m)) ≃ Fin d :=
  Equiv.ofBijective (fun p ↦ blockIndex hb p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨blockIndex_injective hb, by simp [hb]⟩)

private lemma localBlockEquiv_apply {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (p : (m : Fin r) × Fin (b m)) : localBlockEquiv hb p = blockIndex hb p.1 p.2 :=
  rfl

private lemma localBlockEquiv_symm_blockIndex {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (m : Fin r) (k : Fin (b m)) :
    (localBlockEquiv hb).symm (blockIndex hb m k) = ⟨m, k⟩ :=
  (localBlockEquiv hb).symm_apply_apply ⟨m, k⟩

private lemma blockIndex_cast {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    {m₁ m₂ : Fin r} (hm : m₁ = m₂) (k : Fin (b m₁)) :
    blockIndex hb m₂ (Fin.cast (congrArg b hm) k) = blockIndex hb m₁ k := by
  subst hm; rfl

private noncomputable def pairSplitEquiv {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hr : 2 ≤ r) (m : Fin (r - 1)) :
    (Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) ⊕
      (j : {j : Fin (r - 1) // j ≠ m}) × Fin (b ⟨j.1, by omega⟩)) ≃ Fin d :=
  let Other := {j : Fin (r - 1) // j ≠ m}
  let mFin : Fin r := ⟨m, by omega⟩
  let rFin : Fin r := ⟨r - 1, by omega⟩
  let eBlock := localBlockEquiv hb
  let toFun : (Fin (b mFin + b rFin) ⊕ (j : Other) × Fin (b ⟨j.1, by omega⟩)) → Fin d :=
    fun s ↦ match s with
      | Sum.inl k => pairBlockIndex hb hr m k
      | Sum.inr ⟨j, a⟩ => blockIndex hb ⟨j.1, by omega⟩ a
  let invFun : Fin d → (Fin (b mFin + b rFin) ⊕ (j : Other) × Fin (b ⟨j.1, by omega⟩)) :=
    fun coord ↦ match eBlock.symm coord with
      | ⟨i, a⟩ =>
        if hi1 : i = mFin then
          Sum.inl ⟨a.1, lt_of_lt_of_le a.isLt (by
            have hbi : b i = b mFin := congrArg b hi1
            omega)⟩
        else if hi2 : i = rFin then
          Sum.inl ⟨b mFin + a.1, by
            have hbi : b i = b rFin := congrArg b hi2
            omega⟩
        else
          let hj_lt : (i : ℕ) < r - 1 := by
            have := i.isLt; have hne : (i : ℕ) ≠ r - 1 := fun h ↦ hi2 (Fin.ext h); omega
          let hj_ne : (⟨i, hj_lt⟩ : Fin (r - 1)) ≠ m := fun h ↦
            hi1 (Fin.ext (by simpa [mFin] using congrArg Fin.val h))
          Sum.inr ⟨⟨⟨i, hj_lt⟩, hj_ne⟩, a⟩
  have hinv_block : ∀ (i : Fin r) (a : Fin (b i)),
      invFun (blockIndex hb i a) =
        if hi1 : i = mFin then
          Sum.inl ⟨a.1, lt_of_lt_of_le a.isLt (by
            have hbi : b i = b mFin := congrArg b hi1
            omega)⟩
        else if hi2 : i = rFin then
          Sum.inl ⟨b mFin + a.1, by
            have hbi : b i = b rFin := congrArg b hi2
            omega⟩
        else
          let hj_lt : (i : ℕ) < r - 1 := by
            have := i.isLt; have hne : (i : ℕ) ≠ r - 1 := fun h ↦ hi2 (Fin.ext h); omega
          let hj_ne : (⟨i, hj_lt⟩ : Fin (r - 1)) ≠ m := fun h ↦
            hi1 (Fin.ext (by simpa [mFin] using congrArg Fin.val h))
          Sum.inr ⟨⟨⟨i, hj_lt⟩, hj_ne⟩, a⟩ := fun i a ↦ by
    dsimp only [invFun]; rw [localBlockEquiv_symm_blockIndex hb i a]
  { toFun := toFun
    invFun := invFun
    left_inv := fun s ↦ by
      have hmr : mFin ≠ rFin := by simp [mFin, rFin, Fin.ext_iff]; omega
      cases s with
      | inl k =>
          dsimp only [toFun]
          rw [pairBlockIndex_apply]
          split_ifs with hk
          · rw [hinv_block mFin ⟨k, hk⟩]
            simp only [↓reduceDIte]
            exact congrArg Sum.inl (Fin.ext rfl)
          · have hk_lt : (k : ℕ) - b mFin < b rFin := by
              have hbm : b mFin = b ⟨m, by omega⟩ := rfl
              have hbr : b rFin = b ⟨r - 1, by omega⟩ := rfl
              have hkis := k.isLt
              omega
            rw [hinv_block rFin ⟨k - b mFin, hk_lt⟩]
            simp only [hmr.symm, ↓reduceDIte]
            exact congrArg Sum.inl (Fin.ext (by
              have hbm : b mFin = b ⟨m, by omega⟩ := rfl
              dsimp only; omega))
      | inr ja =>
          rcases ja with ⟨j, a⟩
          have hne1 : (⟨j.1, by omega⟩ : Fin r) ≠ mFin := fun h ↦
            j.2 (Fin.ext (by simpa [mFin] using congrArg Fin.val h))
          have hne2 : (⟨j.1, by omega⟩ : Fin r) ≠ rFin := by
            simp [rFin, Fin.ext_iff]; omega
          dsimp only [toFun]
          rw [hinv_block ⟨j.1, by omega⟩ a]
          simp only [hne1, hne2, ↓reduceDIte]
    right_inv := fun coord ↦ by
      dsimp only [invFun]
      rcases hsymm : eBlock.symm coord with ⟨i, a⟩
      have hcoord : blockIndex hb i a = coord := by
        rw [← localBlockEquiv_apply hb ⟨i, a⟩, ← hsymm, eBlock.apply_symm_apply]
      split_ifs with hi1 hi2
      · dsimp only [toFun]
        rw [pairBlockIndex_apply]
        have hlt : (a : ℕ) < b mFin := by rw [← hi1]; exact a.isLt
        split_ifs with hlt'
        · have hcast : (⟨(a : ℕ), hlt'⟩ : Fin (b mFin)) = Fin.cast (congrArg b hi1) a := rfl
          rw [hcast, blockIndex_cast hb hi1 a, hcoord]
        · exfalso; exact hlt' hlt
      · dsimp only [toFun]
        rw [pairBlockIndex_apply]
        have hge : ¬ (b mFin + (a : ℕ) < b mFin) := by omega
        split_ifs with hlt'
        · exfalso; exact hge hlt'
        · have ha_eq : b mFin + (a : ℕ) - b mFin = (a : ℕ) := by omega
          have hbi : b i = b rFin := congrArg b hi2
          have hlt_br : b mFin + (a : ℕ) - b mFin < b rFin := by
            have := a.isLt; omega
          have hcast : (⟨b mFin + (a : ℕ) - b mFin, hlt_br⟩ : Fin (b rFin)) =
              Fin.cast hbi a := by
            ext; exact ha_eq
          rw [hcast, blockIndex_cast hb hi2 a, hcoord]
      · dsimp only [toFun]
        have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin r) = i := Fin.ext rfl
        rw [← blockIndex_cast hb hi_eq]
        exact hcoord }

private lemma pairSplitEquiv_inl {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d)
    (hr : 2 ≤ r) (m : Fin (r - 1)) (k : Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩)) :
    pairSplitEquiv hb hr m (Sum.inl k) = pairBlockIndex hb hr m k :=
  rfl

/-- Theorem `\ref{maintheorem325fer}` (lines 509–622 of `cly-Fermi-final.tex`): let
`d = ∑_{j=1}^r d_j` with `r ≥ 3`, `d_j ≥ 1`, and `d - d_m - d_r ≥ 2` for each `1 ≤ m ≤ r - 1`.
If `V, Y` are complex `Γ`-periodic generalized Fermi isospectral potentials that are both
`(d₁, ..., d_{r-1}) ⊕ dᵣ`-separable, then for each `m ∈ {1, ..., r - 1}` there exist
shifts `U_{m;1}, U_{m;2} : ℤ^{dᵣ} → ℂ` such that
`(ñ_m, ñ_r) ↦ V_m(ñ_m, ñ_r) + U_{m;1}(ñ_r)` and `(ñ_m, ñ_r) ↦ Y_m(ñ_m, ñ_r) + U_{m;2}(ñ_r)`
are `Γ_m × Γ_r`-periodic and Floquet isospectral on `ℤ^{d_m + d_r}`. -/
theorem component_floquetIsospectral_of_isGenFermiIsospectral
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (hr : 3 ≤ r)
    (hdim : ∀ m : Fin (r - 1), 2 ≤ d - b ⟨m, by omega⟩ - b ⟨r - 1, by omega⟩)
    {V Y : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y)
    {lam1 lam2 : ℂ} (hfermi : IsGenFermiIsospectral hq V Y lam1 lam2)
    {Vblk Yblk : ∀ m : Fin (r - 1), (Fin (b ⟨m, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) → ℂ}
    (hV_sep : ∀ n : Fin d → ℤ, V n = ∑ m : Fin (r - 1), Vblk m (pairBlockSlice hb (by omega) m n))
    (hY_sep : ∀ n : Fin d → ℤ, Y n = ∑ m : Fin (r - 1), Yblk m (pairBlockSlice hb (by omega) m n))
    (m : Fin (r - 1)) :
    let bm := b ⟨m, by omega⟩
    let br := b ⟨r - 1, by omega⟩
    let qPair : Fin (bm + br) → ℕ := fun k ↦ q (pairBlockIndex hb (by omega) m k)
    ∃ U1 U2 : (Fin br → ℤ) → ℂ,
      IsLatticePeriodic qPair
        (fun k ↦ Vblk m k + U1 (fun i : Fin br ↦ k ⟨bm + i, by omega⟩)) ∧
      IsLatticePeriodic qPair
        (fun k ↦ Yblk m k + U2 (fun i : Fin br ↦ k ⟨bm + i, by omega⟩)) ∧
      IsFloquetIsospectral (fun k ↦ hq (pairBlockIndex hb (by omega) m k))
        (fun k ↦ Vblk m k + U1 (fun i : Fin br ↦ k ⟨bm + i, by omega⟩))
        (fun k ↦ Yblk m k + U2 (fun i : Fin br ↦ k ⟨bm + i, by omega⟩)) := by
  classical
  dsimp only
  let bm := b ⟨m, by omega⟩
  let br := b ⟨r - 1, by omega⟩
  let idx := pairBlockIndex hb (by omega) m
  have hidx : Function.Injective idx := pairBlockIndex_injective hb (by omega) m
  let qPair : Fin (bm + br) → ℕ := fun k ↦ q (idx k)
  let B : Finset (Fin d) := Finset.univ.image idx
  have hB_card : B.card = bm + br := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  have hBc_card : 2 ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff]
    have hinter : (B ∩ Finset.univ).card = bm + br := by rw [Finset.inter_univ, hB_card]
    have huniv : (Finset.univ : Finset (Fin d)).card = d := by simp
    have hd_m := hdim m; omega
  let Other := {j : Fin (r - 1) // j ≠ m}
  let dimOther : Other → ℕ := fun j ↦ b ⟨j.1, by omega⟩
  let eSplit : (Fin (bm + br) ⊕ (j : Other) × Fin (dimOther j)) ≃ Fin d :=
    pairSplitEquiv hb (by omega) m
  have hSplit : ∀ a : Fin (bm + br), eSplit (Sum.inl a) = idx a :=
    pairSplitEquiv_inl hb (by omega) m
  obtain ⟨hVm_per, hVm_avg, hVm_dft⟩ :=
    avgOverOther_periodic_and_dft hq idx eSplit hSplit hV
  obtain ⟨hYm_per, hYm_avg, hYm_dft⟩ :=
    avgOverOther_periodic_and_dft hq idx eSplit hSplit hY
  have hiso := isFloquetIsospectral_subblock_of_isGenFermiIsospectral hq hq_cop hidx hBc_card
    hfermi hVm_avg hYm_avg hVm_dft hYm_dft
  let qOther : ∀ j : Other, Fin (dimOther j) → ℕ := fun j a ↦ q (eSplit (Sum.inr ⟨j, a⟩))
  let U1₀ : (Fin br → ℤ) → ℂ := fun nr ↦ ∑ j : Other,
    ((totalPeriod (qOther j) : ℂ))⁻¹ *
      ∑ nj : FundDom (qOther j), Vblk j.1 (pairConcat (fundDomToInt nj) nr)
  let U2₀ : (Fin br → ℤ) → ℂ := fun nr ↦ ∑ j : Other,
    ((totalPeriod (qOther j) : ℂ))⁻¹ *
      ∑ nj : FundDom (qOther j), Yblk j.1 (pairConcat (fundDomToInt nj) nr)
  let avgV : (Fin (bm + br) → ℤ) → ℂ := avgOverOther q eSplit V
  let avgY : (Fin (bm + br) → ℤ) → ℂ := avgOverOther q eSplit Y
  let u1 : ℂ := -latticeAvg qPair avgV
  let u2 : ℂ := -latticeAvg qPair avgY
  let eOther : {j : Fin (r - 1) // j ∈ Finset.univ.erase m} ≃ Other :=
    Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]
  have hmatch : ∀ (W : (Fin d → ℤ) → ℂ)
      (Wblk : ∀ j : Fin (r - 1), (Fin (b ⟨j, by omega⟩ + b ⟨r - 1, by omega⟩) → ℤ) → ℂ)
      (hW_sep : ∀ n : Fin d → ℤ,
        W n = ∑ j : Fin (r - 1), Wblk j (pairBlockSlice hb (by omega) j n))
      (k : Fin (bm + br) → ℤ),
      Wblk m k +
        (∑ j : Other, ((totalPeriod (qOther j) : ℂ))⁻¹ *
          ∑ nj : FundDom (qOther j),
            Wblk j.1 (pairConcat (fundDomToInt nj) (fun i : Fin br ↦ k ⟨bm + i, by omega⟩))) =
      avgOverOther q eSplit W k := by
    intro W Wblk hW_sep k
    let ktail : Fin br → ℤ := fun i ↦ k ⟨bm + i, by omega⟩
    have hother_slice : ∀ (α : ∀ j : Other, FundDom (qOther j)) (j : Other),
        pairBlockSlice hb (by omega) j.1 (fun coord ↦
          Sum.elim k (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) =
        pairConcat (fundDomToInt (α j)) ktail := by
      intro α j; ext a
      simp only [pairBlockSlice_apply, pairBlockIndex_apply, pairConcat]
      split_ifs with ha
      · have hsymm : eSplit.symm (blockIndex hb ⟨j.1, by omega⟩ ⟨a, ha⟩) =
            Sum.inr ⟨j, ⟨a, ha⟩⟩ :=
          eSplit.symm_apply_eq.mpr rfl
        rw [hsymm]; rfl
      · let aSub : ℕ := (a : ℕ) - dimOther j
        have haSub : aSub < br := by dsimp [aSub, dimOther, br]; omega
        let kArg : Fin (bm + br) := ⟨bm + aSub, Nat.add_lt_add_left haSub bm⟩
        have hcoord : blockIndex hb ⟨r - 1, by omega⟩ ⟨a - dimOther j, haSub⟩ = idx kArg := by
          dsimp only [idx, kArg]
          have hge : ¬ (bm + aSub < bm) := by omega
          rw [pairBlockIndex_apply, dite_eq_right hge]
          exact congrArg (blockIndex hb ⟨r - 1, by omega⟩)
            (Fin.ext (by dsimp only [aSub]; exact (Nat.add_sub_cancel_left _ _).symm))
        have hsymm : eSplit.symm (blockIndex hb ⟨r - 1, by omega⟩ ⟨a - dimOther j, haSub⟩) =
            Sum.inl kArg := by
          rw [hcoord]; exact eSplit.symm_apply_eq.mpr (hSplit kArg).symm
        rw [hsymm]; rfl
    have hdecomp : ∀ α : ∀ j : Other, FundDom (qOther j),
        W (fun coord ↦ Sum.elim k (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) =
        Wblk m k + ∑ j : Other, Wblk j.1 (pairConcat (fundDomToInt (α j)) ktail) := by
      intro α; rw [hW_sep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]; congr 1
      · congr 1; ext a
        have hsymm : eSplit.symm (idx a) = Sum.inl a := eSplit.symm_apply_eq.mpr (hSplit a).symm
        simp [pairBlockSlice_apply, idx, hsymm]
      · rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (Equiv.sum_comp eOther (fun j : Other ↦ Wblk j.1 (pairConcat (fundDomToInt (α j)) ktail)))
        change Wblk j.1 (pairBlockSlice hb (by omega) j.1 _) =
          Wblk (eOther j).1 (pairConcat (fundDomToInt (α (eOther j))) ktail)
        exact congrArg (Wblk j.1) (hother_slice α (eOther j))
    have havg : avgOverOther q eSplit W k =
        ((∏ j : Other, totalPeriod (qOther j) : ℂ))⁻¹ *
          ∑ α : ∀ j : Other, FundDom (qOther j),
            W (fun coord ↦
              Sum.elim k (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) := by
      dsimp only [qOther]
      exact avgOverOther_def q eSplit W k
    have hcancel := avg_other_decomp_cancel qOther (fun _ _ ↦ hq _) (Wblk m k)
      (fun j nj ↦ Wblk j.1 (pairConcat nj ktail))
    have hsum_eq :
        (∑ α : ∀ j : Other, FundDom (qOther j),
          W (fun coord ↦ Sum.elim k (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord))) =
        ∑ α : ∀ j : Other, FundDom (qOther j),
          (Wblk m k + ∑ j : Other, Wblk j.1 (pairConcat (fundDomToInt (α j)) ktail)) :=
      Finset.sum_congr rfl fun α _ ↦ hdecomp α
    exact hcancel.symm.trans ((congrArg _ hsum_eq.symm).trans havg.symm)
  have hV_rel : (fun k : Fin (bm + br) → ℤ ↦
      Vblk m k + (U1₀ (fun i : Fin br ↦ k ⟨bm + i, by omega⟩) + u1)) =
      fun k ↦ avgV k - latticeAvg qPair avgV := by
    ext k; dsimp [U1₀, u1, avgV]; rw [← add_assoc, hmatch V Vblk hV_sep k]; ring
  have hY_rel : (fun k : Fin (bm + br) → ℤ ↦
      Yblk m k + (U2₀ (fun i : Fin br ↦ k ⟨bm + i, by omega⟩) + u2)) =
      fun k ↦ avgY k - latticeAvg qPair avgY := by
    ext k; dsimp [U2₀, u2, avgY]; rw [← add_assoc, hmatch Y Yblk hY_sep k]; ring
  refine ⟨fun nr ↦ U1₀ nr + u1, fun nr ↦ U2₀ nr + u2, ?_, ?_, ?_⟩
  · rw [hV_rel]; exact hVm_per
  · rw [hY_rel]; exact hYm_per
  · rw [hV_rel, hY_rel]; exact hiso

/-- Theorem `\ref{theoliucpam}` (II) (lines 119–120 of `cly-Fermi-final.tex`): if complex
`Γ`-periodic `(d₁, ..., dᵣ)`-separable potentials `V = ⊕_{m=1}^r V_m` and `Y = ⊕_{m=1}^r Y_m` are
Fermi isospectral on `ℤ^d`, then for every block `m` with `d - d_m ≥ 2` (in particular for every
`m ∈ {1, ..., r}` whenever `r ≥ 3`), the shifted component potentials `V_m - [V_m]` and
`Y_m - [Y_m]` are `Γ_m`-periodic and Floquet isospectral on `ℤ^{d_m}`. -/
theorem liu_cpam_part2_of_maintheorem325fer
    (hq : ∀ j, 0 < q j) (hq_cop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    {r : ℕ} {b : Fin r → ℕ} (hb : ∑ m, b m = d) (_hr : 2 ≤ r)
    {V Y : (Fin d → ℤ) → ℂ} (hV : IsLatticePeriodic q V) (hY : IsLatticePeriodic q Y)
    {Vblk Yblk : ∀ m : Fin r, (Fin (b m) → ℤ) → ℂ}
    (hV_sep : ∀ n : Fin d → ℤ, V n = ∑ m : Fin r, Vblk m (blockSlice hb m n))
    (hY_sep : ∀ n : Fin d → ℤ, Y n = ∑ m : Fin r, Yblk m (blockSlice hb m n))
    (hfermi : ∃ lam : ℂ, IsFermiIsospectral hq V Y lam)
    (m : Fin r) (hm : 2 ≤ d - b m) :
    let qm : Fin (b m) → ℕ := fun a ↦ q (blockIndex hb m a)
    ∃ c1 c2 : ℂ,
      IsLatticePeriodic qm (fun x ↦ Vblk m x + c1) ∧
      IsLatticePeriodic qm (fun x ↦ Yblk m x + c2) ∧
      IsFloquetIsospectral (fun a ↦ hq (blockIndex hb m a))
        (fun x ↦ Vblk m x + c1) (fun x ↦ Yblk m x + c2) := by
  classical
  dsimp only
  obtain ⟨lam, hlam⟩ := hfermi
  let idx := blockIndex hb m
  have hidx : Function.Injective idx := fun a₁ a₂ h ↦ by
    have hsig : (⟨m, a₁⟩ : (i : Fin r) × Fin (b i)) = ⟨m, a₂⟩ := blockIndex_injective hb h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  let qm : Fin (b m) → ℕ := fun a ↦ q (idx a)
  let B : Finset (Fin d) := Finset.univ.image idx
  have hB_card : B.card = b m := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  have hBc_card : 2 ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff]
    have hinter : (B ∩ Finset.univ).card = b m := by rw [Finset.inter_univ, hB_card]
    have huniv : (Finset.univ : Finset (Fin d)).card = d := by simp
    omega
  let Other := {j : Fin r // j ≠ m}
  let dimOther : Other → ℕ := fun j ↦ b j.1
  let eBlock := localBlockEquiv hb
  let eSplit : (Fin (b m) ⊕ (j : Other) × Fin (dimOther j)) ≃ Fin d :=
    { toFun := fun s ↦ match s with
        | Sum.inl a => idx a
        | Sum.inr ⟨j, a⟩ => blockIndex hb j.1 a
      invFun := fun coord ↦
        let p := eBlock.symm coord
        if hp : p.1 = m then Sum.inl (Fin.cast (congrArg b hp) p.2)
        else Sum.inr ⟨⟨p.1, hp⟩, p.2⟩
      left_inv := fun s ↦ by
        cases s with
        | inl a =>
            have hsymm : eBlock.symm (blockIndex hb m a) = ⟨m, a⟩ :=
              localBlockEquiv_symm_blockIndex hb m a
            dsimp only [idx]; rw [hsymm]; simp only [↓reduceDIte]; rfl
        | inr ja =>
            rcases ja with ⟨j, a⟩
            have hsymm : eBlock.symm (blockIndex hb j.1 a) = ⟨j.1, a⟩ :=
              localBlockEquiv_symm_blockIndex hb j.1 a
            dsimp only; rw [hsymm]; simp only [j.2, ↓reduceDIte]; rfl
      right_inv := fun coord ↦ by
        dsimp only; split_ifs with hp
        · dsimp only [idx]
          rw [blockIndex_cast hb hp, ← localBlockEquiv_apply hb, eBlock.apply_symm_apply]
        · dsimp only
          rw [← localBlockEquiv_apply hb]; exact eBlock.apply_symm_apply coord }
  obtain ⟨hVm_per, hVm_avg, hVm_dft⟩ :=
    avgOverOther_periodic_and_dft hq idx eSplit (fun _ ↦ rfl) hV
  obtain ⟨hYm_per, hYm_avg, hYm_dft⟩ :=
    avgOverOther_periodic_and_dft hq idx eSplit (fun _ ↦ rfl) hY
  have hiso := isFloquetIsospectral_subblock_of_isGenFermiIsospectral hq hq_cop hidx hBc_card
    hlam.isGenFermiIsospectral hVm_avg hYm_avg hVm_dft hYm_dft
  let qOther : ∀ j : Other, Fin (dimOther j) → ℕ := fun j a ↦ q (eSplit (Sum.inr ⟨j, a⟩))
  let avgV : (Fin (b m) → ℤ) → ℂ := avgOverOther q eSplit V
  let avgY : (Fin (b m) → ℤ) → ℂ := avgOverOther q eSplit Y
  let eOther : {j : Fin r // j ∈ Finset.univ.erase m} ≃ Other :=
    Equiv.subtypeEquivRight fun j ↦ by simp [Finset.mem_erase]
  have hmatch_block : ∀ (W : (Fin d → ℤ) → ℂ) (Wblk : ∀ j : Fin r, (Fin (b j) → ℤ) → ℂ)
      (hW_sep : ∀ n : Fin d → ℤ, W n = ∑ j : Fin r, Wblk j (blockSlice hb j n))
      (x : Fin (b m) → ℤ),
      avgOverOther q eSplit W x =
      Wblk m x + ∑ j : Other,
        ((totalPeriod (qOther j) : ℂ))⁻¹ *
          ∑ nj : FundDom (qOther j), Wblk j.1 (fundDomToInt nj) := by
    intro W Wblk hW_sep x
    have hother_slice : ∀ (α : ∀ j : Other, FundDom (qOther j)) (j : Other),
        blockSlice hb j.1 (fun coord ↦
          Sum.elim x (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) =
        fundDomToInt (α j) := by
      intro α j; ext a
      have hsymm : eSplit.symm (blockIndex hb j.1 a) = Sum.inr ⟨j, a⟩ :=
        eSplit.symm_apply_eq.mpr rfl
      simp only [blockSlice_apply]
      rw [hsymm]; rfl
    have hdecomp : ∀ α : ∀ j : Other, FundDom (qOther j),
        W (fun coord ↦ Sum.elim x (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) =
        Wblk m x + ∑ j : Other, Wblk j.1 (fundDomToInt (α j)) := by
      intro α; rw [hW_sep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]; congr 1
      · congr 1; ext a
        have hsymm : eSplit.symm (idx a) = Sum.inl a := eSplit.symm_apply_eq.mpr rfl
        simp [blockSlice_apply, idx, hsymm]
      · rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (Equiv.sum_comp eOther (fun j : Other ↦ Wblk j.1 (fundDomToInt (α j))))
        exact congrArg (Wblk j.1) (hother_slice α (eOther j))
    have havg : avgOverOther q eSplit W x =
        ((∏ j : Other, totalPeriod (qOther j) : ℂ))⁻¹ *
          ∑ α : ∀ j : Other, FundDom (qOther j),
            W (fun coord ↦
              Sum.elim x (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord)) := by
      dsimp only [qOther]
      exact avgOverOther_def q eSplit W x
    have hcancel := avg_other_decomp_cancel qOther (fun _ _ ↦ hq _) (Wblk m x)
      (fun j nj ↦ Wblk j.1 nj)
    have hsum_eq :
        (∑ α : ∀ j : Other, FundDom (qOther j),
          W (fun coord ↦ Sum.elim x (fun jk ↦ fundDomToInt (α jk.1) jk.2) (eSplit.symm coord))) =
        ∑ α : ∀ j : Other, FundDom (qOther j),
          (Wblk m x + ∑ j : Other, Wblk j.1 (fundDomToInt (α j))) :=
      Finset.sum_congr rfl fun α _ ↦ hdecomp α
    exact havg.trans ((congrArg _ hsum_eq).trans hcancel)
  let c1 : ℂ := (∑ j : Other, ((totalPeriod (qOther j) : ℂ))⁻¹ *
    ∑ nj : FundDom (qOther j), Vblk j.1 (fundDomToInt nj)) - latticeAvg qm avgV
  let c2 : ℂ := (∑ j : Other, ((totalPeriod (qOther j) : ℂ))⁻¹ *
    ∑ nj : FundDom (qOther j), Yblk j.1 (fundDomToInt nj)) - latticeAvg qm avgY
  have hV_rel : (fun x : Fin (b m) → ℤ ↦ Vblk m x + c1) = fun x ↦ avgV x - latticeAvg qm avgV := by
    ext x; dsimp [c1, avgV]; rw [← add_sub_assoc, hmatch_block V Vblk hV_sep x]
  have hY_rel : (fun x : Fin (b m) → ℤ ↦ Yblk m x + c2) = fun x ↦ avgY x - latticeAvg qm avgY := by
    ext x; dsimp [c2, avgY]; rw [← add_sub_assoc, hmatch_block Y Yblk hY_sep x]
  refine ⟨c1, c2, ?_, ?_, ?_⟩
  · rw [hV_rel]; exact hVm_per
  · rw [hY_rel]; exact hYm_per
  · rw [hV_rel, hY_rel]; exact hiso

end Papers.arxiv_2511_03940
