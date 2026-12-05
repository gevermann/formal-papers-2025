module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.GueMoments

import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Moments of Classical Gaussian Ensembles and Locally Orientable Genus Expansions

Formalization of the Gaussian orthogonal ensemble (GOE) trace moments and locally orientable
ribbon-graph genus expansion from Section 1.1 and their order `1/N` and order `1/N²` non-crossing
annular pairing asymptotics from Sections 2.1 and 2.3 of Rahman, Munoz George, and Mingo
(`arXiv:2510.22308v1`, 2025-10-25), while publicly re-exporting the GUE moment expansions from
`Papers.arxiv_2510_22308.GueMoments`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308` (together with the GUE moment
declarations re-exported from `Papers.arxiv_2510_22308.GueMoments`):

- **GOE Moments & Locally Orientable Genus Expansion**:
  `instDecidablePredIsLocallyOrientableRibbonGraph`, `goeMoment`, `goeMoment_def`,
  `goeMoment_zero`, `goeMoment_of_odd`, `goeMoment_eq_sum_locallyOrientable`,
  `goeMoment_eq_sum_ribbonGraphs`, `goeMoment_genus_expansion`.
- **GOE Order `1/N` and Order `1/N²` Expansions**:
  `goeMoment_eq_catalan_add_symAnnular_add_remainder`, `isBigO_goeMoment_sub_order_one`,
  `goeMoment_eq_catalan_add_symAnnular_add_torus_klein_add_remainder`,
  `isBigO_goeMoment_sub_order_two`, `normalized_scaled_goeMoment_eq`,
  `isBigO_normalized_scaled_goeMoment_sub_order_one`,
  `isBigO_normalized_scaled_goeMoment_sub_order_two_cube`,
  `isBigO_normalized_scaled_goeMoment_sub_order_two`.
- **Concrete GOE Moment Benchmark**:
  `goeMoment_two`.

## Formalization notes

- The permutation encodings `orientableRibbonGraphs g n` and `nonorientableRibbonGraphs k n`
  require `0 < n` (since `orientableRibbonGraphs 0 0 = ∅` whereas `Tr(H ^ 0) = N`), so the genus
  expansions carry the explicit guard `0 < n`, while `gueMoment_zero` and `goeMoment_zero` record
  the `n = 0` identity `Tr(I_N) = N` separately.
- For the normalized `1/N²` GOE expansion, the remainder after the `1/N²` term vanishes for
  `n = 2` and decays as `O(N⁻³)` for all even `n > 0`, which also implies the `O(N⁻²)` bound
  stated in the source.

## Source correspondence

- `arXiv:2510.22308v1`:
  - `\label{prop2}` (lines 204–220): `goeMoment`, `goeMoment_of_odd`,
    `goeMoment_eq_sum_locallyOrientable`, `goeMoment_eq_sum_ribbonGraphs`,
    `goeMoment_genus_expansion`.
  - `\label{s2.1}`, `\eqref{mngoe1}`, `\eqref{mngoe2}` (lines 412–421):
    `goeMoment_eq_catalan_add_symAnnular_add_remainder`, `isBigO_goeMoment_sub_order_one`,
    `normalized_scaled_goeMoment_eq`, `isBigO_normalized_scaled_goeMoment_sub_order_one`.
  - `\label{s2.3}` (lines 627–635):
    `goeMoment_eq_catalan_add_symAnnular_add_torus_klein_add_remainder`,
    `isBigO_goeMoment_sub_order_two`, `isBigO_normalized_scaled_goeMoment_sub_order_two_cube`,
    `isBigO_normalized_scaled_goeMoment_sub_order_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Asymptotics Filter Finset MeasureTheory
open scoped BigOperators

/-! ### 1. Combinatorial Orbit-Counting and Locally Orientable Ribbon Graph Helpers -/

section Helpers

/-- Decidability of `IsLocallyOrientableRibbonGraph` for finite enumerations. -/
instance instDecidablePredIsLocallyOrientableRibbonGraph (n : ℕ) :
    DecidablePred (IsLocallyOrientableRibbonGraph (n := n)) := fun τ₁ ↦
  decidable_of_iff
    (0 < n ∧ 2 ∣ n ∧ TauCeti.IsPerfectMatching τ₁ ∧ tau0 n * τ₁ = τ₁ * tau0 n ∧
      TauCeti.IsPerfectMatching (tau0 n * τ₁))
    (by simp [isLocallyOrientableRibbonGraph_iff, even_iff_two_dvd])

private lemma prod_ite_one_zero {α R : Type*} [CommMonoidWithZero R] (s : Finset α)
    (P : α → Prop) [DecidablePred P] [Decidable (∀ x ∈ s, P x)] :
    (∏ x ∈ s, if P x then (1 : R) else 0) = if ∀ x ∈ s, P x then 1 else 0 := by
  by_cases h : ∀ x ∈ s, P x
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    exact Finset.prod_eq_one fun x hx ↦ ite_eq_left_iff.mpr fun hc ↦ (hc (h x hx)).elim
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    push Not at h
    obtain ⟨x, hx, hnx⟩ := h
    exact Finset.prod_eq_zero hx (ite_eq_right_iff.mpr fun hc ↦ (hnx hc).elim)

private lemma sigma_fin_subtype_ext {α : Type*} {m : ℕ} {P : ℕ → Set α}
    {x₁ x₂ : Σ k : Fin m, P k.1} (h1 : x₁.1.1 = x₂.1.1) (h2 : x₁.2.1 = x₂.2.1) :
    x₁ = x₂ := by
  rcases x₁ with ⟨⟨k₁, hk₁⟩, ⟨a₁, ha₁⟩⟩
  rcases x₂ with ⟨⟨k₂, hk₂⟩, ⟨a₂, ha₂⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

private lemma card_nonorientableRibbonGraphs_two_two :
    Fintype.card (nonorientableRibbonGraphs 2 2) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨τ₁, hτ₁⟩ ↦ ?_⟩
  have hcnt := ((mem_nonorientableRibbonGraphs_iff).mp hτ₁).2.2.2.2
  have _ : Nonempty (Fin 2 × Bool) := ⟨((0 : Fin 2), true)⟩
  have hpos := (tau2 2 * τ₁).orbitCount_pos
  omega

private lemma card_ncKleinPairing_two : Fintype.card (ncKleinPairing 2) = 0 := by
  rw [← card_nonorientableRibbonGraphs_two 2, card_nonorientableRibbonGraphs_two_two]

private def vertexIdx (n : ℕ) (p : Fin n × Bool) : Fin n :=
  cond p.2 p.1 (finRotate n p.1)

private lemma vertexIdx_true (n : ℕ) (u : Fin n) : vertexIdx n (u, true) = u := rfl

private lemma vertexIdx_false (n : ℕ) (u : Fin n) :
    vertexIdx n (u, false) = finRotate n u := rfl

private lemma vertexIdx_tau2 (n : ℕ) (p : Fin n × Bool) :
    vertexIdx n (tau2 n p) = vertexIdx n p := by
  rcases p with ⟨u, (_ | _)⟩
  · rw [tau2_apply_false, vertexIdx_true, vertexIdx_false]
  · rw [tau2_apply_true, vertexIdx_false, Equiv.apply_symm_apply, vertexIdx_true]

private lemma sum_ite_forall_vertexIdx_eq_pow_card_mapFace (N n : ℕ)
    (τ₁ : Equiv.Perm (Fin n × Bool))
    [DecidablePred fun i : Fin n → Fin N ↦
      ∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p)] :
    (∑ i : Fin n → Fin N,
        if ∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p) then (1 : ℝ) else 0) =
      (N : ℝ) ^ Fintype.card (MapFace τ₁ (tau2 n)) := by
  classical
  have hinv_closure : ∀ (i : Fin n → Fin N),
      (∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p)) →
      ∀ g ∈ Subgroup.closure ({τ₁, tau2 n} : Set (Equiv.Perm (Fin n × Bool))),
        ∀ z : Fin n × Bool, i (vertexIdx n (g z)) = i (vertexIdx n z) := fun i hi g hg ↦ by
    induction hg using Subgroup.closure_induction with
    | mem f hf =>
      intro z
      rcases hf with rfl | rfl
      · exact hi z
      · rw [vertexIdx_tau2]
    | one => intro z; rfl
    | mul f₁ f₂ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
    | inv f _ ih =>
      intro z
      have h := ih (f⁻¹ z)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm
  have hmk_vertexIdx : ∀ p : Fin n × Bool,
      PairOrbit.mk τ₁ (tau2 n) (vertexIdx n p, true) = PairOrbit.mk τ₁ (tau2 n) p := by
    rintro ⟨u, (_ | _)⟩
    · rw [vertexIdx_false, ← tau2_apply_false n u, PairOrbit.mk_apply_right]
    · rw [vertexIdx_true]
  let S :=
    {i : Fin n → Fin N // ∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p)}
  let e : S ≃ (MapFace τ₁ (tau2 n) → Fin N) :=
    { toFun := fun ⟨i, hi⟩ ↦ Quotient.lift (fun p ↦ i (vertexIdx n p)) fun p q h ↦ by
        obtain ⟨⟨g, hg⟩, hgp⟩ := (MulAction.orbitRel_apply.mp h)
        change g q = p at hgp
        rw [← hgp]
        exact hinv_closure i hi g hg q
      invFun := fun f ↦ ⟨fun u ↦ f (PairOrbit.mk τ₁ (tau2 n) (u, true)), fun p ↦ by
        dsimp only
        rw [hmk_vertexIdx (τ₁ p), hmk_vertexIdx p, PairOrbit.mk_apply_left]⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun u ↦ rfl)
      right_inv := fun f ↦ funext fun q ↦ by
        induction q using PairOrbit.ind with | _ p =>
        change f (PairOrbit.mk τ₁ (tau2 n) (vertexIdx n p, true)) = f (PairOrbit.mk τ₁ (tau2 n) p)
        rw [hmk_vertexIdx p] }
  calc
    (∑ i : Fin n → Fin N,
        if ∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p) then (1 : ℝ) else 0)
      = ((Finset.univ.filter fun i : Fin n → Fin N ↦
          ∀ p : Fin n × Bool, i (vertexIdx n (τ₁ p)) = i (vertexIdx n p)).card : ℝ) := by
          simp
    _ = (Fintype.card S : ℝ) := by rw [Fintype.card_subtype]
    _ = (Fintype.card (MapFace τ₁ (tau2 n) → Fin N) : ℝ) := by rw [Fintype.card_congr e]
    _ = (N : ℝ) ^ Fintype.card (MapFace τ₁ (tau2 n)) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

private def twistBit {n : ℕ} (π : TauCeti.PerfectMatching (Fin n)) (t : Finset (Fin n))
    (u : Fin n) : Bool :=
  decide (if u < π.1 u then u ∈ t else π.1 u ∈ t)

private lemma twistBit_apply {n : ℕ} (π : TauCeti.PerfectMatching (Fin n)) (t : Finset (Fin n))
    (u : Fin n) : twistBit π t (π.1 u) = twistBit π t u := by
  dsimp only [twistBit]
  rcases lt_trichotomy u (π.1 u) with hlt | heq | hgt
  · have hnot : ¬ (π.1 u < u) := lt_asymm hlt
    by_cases hu : u ∈ t <;> simp [π.apply_apply, hlt, hnot, hu]
  · exact (π.apply_ne u heq.symm).elim
  · have hnot : ¬ (u < π.1 u) := not_lt_of_gt hgt
    by_cases hv : π.1 u ∈ t <;> simp [π.apply_apply, hgt, hnot, hv]

private lemma twistBit_eq_decide_of_lt {n : ℕ} (π : TauCeti.PerfectMatching (Fin n))
    (t : Finset (Fin n)) {u : Fin n} (hu : u < π.1 u) :
    twistBit π t u = decide (u ∈ t) := by
  simp [twistBit, hu]

private def mkLocallyOrientablePerm {n : ℕ} (π : TauCeti.PerfectMatching (Fin n))
    (t : Finset (Fin n)) : Equiv.Perm (Fin n × Bool) where
  toFun p := (π.1 p.1, if twistBit π t p.1 then p.2 else !p.2)
  invFun p := (π.1 p.1, if twistBit π t p.1 then p.2 else !p.2)
  left_inv p := by
    rcases p with ⟨u, b⟩
    simp only
    rw [twistBit_apply, π.apply_apply]
    cases twistBit π t u <;> cases b <;> rfl
  right_inv p := by
    rcases p with ⟨u, b⟩
    simp only
    rw [twistBit_apply, π.apply_apply]
    cases twistBit π t u <;> cases b <;> rfl

private lemma isLocallyOrientable_mkLocallyOrientablePerm {n : ℕ} (hn : 0 < n)
    (π : TauCeti.PerfectMatching (Fin n)) (t : Finset (Fin n)) :
    IsLocallyOrientableRibbonGraph (mkLocallyOrientablePerm π t) := by
  have hpm : TauCeti.IsPerfectMatching (mkLocallyOrientablePerm π t) := by
    rw [TauCeti.isPerfectMatching_iff]
    refine ⟨(mkLocallyOrientablePerm π t).left_inv, fun ⟨u, b⟩ h ↦ ?_⟩
    exact π.apply_ne u (congrArg Prod.fst h)
  have hcomm : tau0 n * mkLocallyOrientablePerm π t = mkLocallyOrientablePerm π t * tau0 n := by
    refine Equiv.ext fun ⟨u, b⟩ ↦ Prod.ext rfl ?_
    dsimp only [Equiv.Perm.mul_apply, mkLocallyOrientablePerm, Equiv.coe_fn_mk, tau0_apply]
    cases twistBit π t u <;> cases b <;> rfl
  have hprod : TauCeti.IsPerfectMatching (tau0 n * mkLocallyOrientablePerm π t) := by
    rw [TauCeti.isPerfectMatching_iff]
    refine ⟨fun ⟨u, b⟩ ↦ ?_, fun ⟨u, b⟩ h ↦ ?_⟩
    · simp only [Equiv.Perm.mul_apply, mkLocallyOrientablePerm, Equiv.coe_fn_mk, tau0_apply,
        twistBit_apply, π.apply_apply]
      cases twistBit π t u <;> cases b <;> rfl
    · exact π.apply_ne u (congrArg Prod.fst h)
  exact isLocallyOrientableRibbonGraph_of_comm hn hpm hcomm hprod

private lemma forall_vertexIdx_mkLocallyOrientablePerm_iff {N n : ℕ}
    (π : TauCeti.PerfectMatching (Fin n)) {t : Finset (Fin n)}
    (ht : t ⊆ Finset.univ.filter fun u : Fin n ↦ u < π.1 u) (i : Fin n → Fin N) :
    (∀ p : Fin n × Bool,
        i (vertexIdx n (mkLocallyOrientablePerm π t p)) = i (vertexIdx n p)) ↔
      (∀ u ∈ t, i u = i (π.1 u) ∧ i (finRotate n u) = i (finRotate n (π.1 u))) ∧
      (∀ u ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u) \ t,
        i u = i (finRotate n (π.1 u)) ∧ i (finRotate n u) = i (π.1 u)) := by
  let s := Finset.univ.filter fun u : Fin n ↦ u < π.1 u
  constructor
  · intro h
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hult : u < π.1 u := (Finset.mem_filter.mp (ht hu)).2
      have htw : twistBit π t u = true := by simp [twistBit_eq_decide_of_lt π t hult, hu]
      have hT := h (u, true)
      have hF := h (u, false)
      simp only [mkLocallyOrientablePerm, Equiv.coe_fn_mk, htw, ↓reduceIte, vertexIdx_true,
        vertexIdx_false] at hT hF
      exact ⟨hT.symm, hF.symm⟩
    · obtain ⟨hus, hunt⟩ := Finset.mem_sdiff.mp hu
      have hult : u < π.1 u := (Finset.mem_filter.mp hus).2
      have htw : twistBit π t u = false := by simp [twistBit_eq_decide_of_lt π t hult, hunt]
      have hT := h (u, true)
      have hF := h (u, false)
      simp only [mkLocallyOrientablePerm, Equiv.coe_fn_mk, htw, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, Bool.not_false, vertexIdx_false, vertexIdx_true] at hT hF
      exact ⟨hT.symm, hF.symm⟩
  · rintro ⟨ht_eq, hs_eq⟩ ⟨u, b⟩
    have hstep : ∀ {v : Fin n},
        (twistBit π t v = true →
          i v = i (π.1 v) ∧ i (finRotate n v) = i (finRotate n (π.1 v))) →
        (twistBit π t v = false →
          i v = i (finRotate n (π.1 v)) ∧ i (finRotate n v) = i (π.1 v)) →
        i (vertexIdx n (mkLocallyOrientablePerm π t (v, b))) = i (vertexIdx n (v, b)) := by
      intro v hvt hvf
      dsimp only [mkLocallyOrientablePerm, Equiv.coe_fn_mk]
      cases htw : twistBit π t v
      · obtain ⟨h1, h2⟩ := hvf htw
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, vertexIdx_true,
            vertexIdx_false, h2]
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, vertexIdx_false,
            vertexIdx_true, h1]
      · obtain ⟨h1, h2⟩ := hvt htw
        cases b
        · simp only [↓reduceIte, vertexIdx_false, h2]
        · simp only [↓reduceIte, vertexIdx_true, h1]
    rcases lt_trichotomy u (π.1 u) with hult | heq | hgt
    · refine hstep (fun htw ↦ ?_) (fun htw ↦ ?_)
      · have hut : u ∈ t := by simpa [twistBit_eq_decide_of_lt π t hult] using htw
        exact ht_eq u hut
      · have hunt : u ∉ t := by simpa [twistBit_eq_decide_of_lt π t hult] using htw
        exact hs_eq u
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hult⟩, hunt⟩)
    · exact (π.apply_ne u heq.symm).elim
    · have hvlt : π.1 u < π.1 (π.1 u) := by rwa [π.apply_apply]
      refine hstep (fun htw ↦ ?_) (fun htw ↦ ?_)
      · have hvt : π.1 u ∈ t := by simpa [twistBit, not_lt_of_gt hgt] using htw
        obtain ⟨h1, h2⟩ := ht_eq (π.1 u) hvt
        rw [π.apply_apply] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      · have hvnt : π.1 u ∉ t := by simpa [twistBit, not_lt_of_gt hgt] using htw
        obtain ⟨h1, h2⟩ := hs_eq (π.1 u)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩, hvnt⟩)
        rw [π.apply_apply] at h1 h2
        exact ⟨h2.symm, h1.symm⟩

private def partnerOf {n : ℕ} (τ₁ : Equiv.Perm (Fin n × Bool)) (u : Fin n) : Fin n :=
  (τ₁ (u, true)).1

private lemma partnerOf_involutive_and_ne {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) :
    Function.Involutive (partnerOf τ₁) ∧ (∀ u : Fin n, partnerOf τ₁ u ≠ u) := by
  have hfst : ∀ x : Fin n × Bool, (τ₁ x).1 = partnerOf τ₁ x.1 := by
    rintro ⟨u, (_ | _)⟩
    · have h := congrArg Prod.fst (DFunLike.congr_fun hcomm (u, true))
      simpa [Equiv.Perm.mul_apply, partnerOf] using h.symm
    · rfl
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · have h := congrArg Prod.fst (hpm.apply_apply (u, true))
    rwa [hfst] at h
  · rcases hx : τ₁ (u, true) with ⟨v, (_ | _)⟩
    · have hv : v = u := by simpa [partnerOf, hx] using hu
      rw [hv] at hx
      exact hprod.apply_ne (u, true) (by simp [Equiv.Perm.mul_apply, hx])
    · have hv : v = u := by simpa [partnerOf, hx] using hu
      rw [hv] at hx
      exact hpm.apply_ne (u, true) hx

private lemma snd_tau1_partnerOf {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n) (u : Fin n) :
    (τ₁ (partnerOf τ₁ u, true)).2 = (τ₁ (u, true)).2 := by
  rcases hx : τ₁ (u, true) with ⟨v, (_ | _)⟩
  · have hv : partnerOf τ₁ u = v := by simp [partnerOf, hx]
    rw [hv]
    have hfalse : τ₁ (u, false) = (v, true) := by
      have hc := DFunLike.congr_fun hcomm (u, true)
      simp only [Equiv.Perm.mul_apply, tau0_apply, Bool.not_true, hx, Bool.not_false] at hc
      exact hc.symm
    have hinv := congrArg Prod.snd (hpm.apply_apply (u, false))
    simpa [hfalse] using hinv
  · have hv : partnerOf τ₁ u = v := by simp [partnerOf, hx]
    rw [hv]
    have hinv := congrArg Prod.snd (hpm.apply_apply (u, true))
    simpa [hx] using hinv

private def partnerMatching {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) : TauCeti.PerfectMatching (Fin n) :=
  let h := partnerOf_involutive_and_ne hpm hcomm hprod
  TauCeti.PerfectMatching.ofInvolutive h.1 h.2

private lemma partnerMatching_apply {n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 n * τ₁ = τ₁ * tau0 n)
    (hprod : TauCeti.IsPerfectMatching (tau0 n * τ₁)) (u : Fin n) :
    (partnerMatching hpm hcomm hprod).1 u = partnerOf τ₁ u :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private lemma sigma_pm_finset_ext {n : ℕ}
    {x₁ x₂ : Σ π : TauCeti.PerfectMatching (Fin n),
      {t : Finset (Fin n) // t ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).powerset}}
    (h1 : x₁.1 = x₂.1) (h2 : x₁.2.1 = x₂.2.1) : x₁ = x₂ := by
  rcases x₁ with ⟨π₁, ⟨t₁, ht₁⟩⟩; rcases x₂ with ⟨π₂, ⟨t₂, ht₂⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private def matchingTwistEquivLocallyOrientable {n : ℕ} (hn : 0 < n) :
    (Σ π : TauCeti.PerfectMatching (Fin n),
      {t : Finset (Fin n) // t ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).powerset}) ≃
      LocallyOrientableRibbonGraph n where
  toFun x := ⟨mkLocallyOrientablePerm x.1 x.2.1,
    isLocallyOrientable_mkLocallyOrientablePerm hn x.1 x.2.1⟩
  invFun τ₁ :=
    let π := partnerMatching τ₁.2.2.2.1 τ₁.2.2.2.2.1 τ₁.2.2.2.2.2
    let t := (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).filter
      fun u ↦ (τ₁.1 (u, true)).2 = true
    ⟨π, ⟨t, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩
  left_inv x := by
    rcases x with ⟨π, ⟨t, ht⟩⟩
    have hsub := Finset.mem_powerset.mp ht
    have hloc := isLocallyOrientable_mkLocallyOrientablePerm hn π t
    let π' := partnerMatching hloc.2.2.1 hloc.2.2.2.1 hloc.2.2.2.2
    have hπ : π' = π := TauCeti.PerfectMatching.ext_of_eqOn (s := Set.univ)
      (fun _ ha ↦ (ha trivial).elim) fun u _ ↦ by rw [partnerMatching_apply]; rfl
    refine sigma_pm_finset_ext hπ ?_
    change ((Finset.univ.filter fun u : Fin n ↦ u < π'.1 u).filter
      fun u ↦ (mkLocallyOrientablePerm π t (u, true)).2 = true) = t
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ]
    constructor
    · rintro ⟨hu, htw⟩
      change (if twistBit π t u then true else false) = true at htw
      simpa [twistBit_eq_decide_of_lt π t hu] using htw
    · intro hut
      have hu := (Finset.mem_filter.mp (hsub hut)).2
      refine ⟨hu, ?_⟩
      change (if twistBit π t u then true else false) = true
      simp [twistBit_eq_decide_of_lt π t hu, hut]
  right_inv τ₁ := by
    apply Subtype.ext
    refine Equiv.ext fun ⟨u, b⟩ ↦ ?_
    have hpm := τ₁.2.2.2.1; have hcomm := τ₁.2.2.2.2.1; have hprod := τ₁.2.2.2.2.2
    let π := partnerMatching hpm hcomm hprod
    let t := (Finset.univ.filter fun x : Fin n ↦ x < π.1 x).filter
      fun x ↦ (τ₁.1 (x, true)).2 = true
    have hπ_apply : ∀ x : Fin n, π.1 x = partnerOf τ₁.1 x := partnerMatching_apply hpm hcomm hprod
    have htw_eq : twistBit π t u = (τ₁.1 (u, true)).2 := by
      rcases lt_trichotomy u (π.1 u) with hult | heq | hgt
      · rw [twistBit_eq_decide_of_lt π t hult]; simp [t, hult]
      · exact (π.apply_ne u heq.symm).elim
      · have hlt' : π.1 u < π.1 (π.1 u) := by rwa [π.apply_apply]
        have hmem : π.1 u ∈ t ↔ (τ₁.1 (u, true)).2 = true := by
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, hlt', true_and]
          rw [hπ_apply u, snd_tau1_partnerOf hpm hcomm u]
        simp [twistBit, not_lt_of_gt hgt, hmem]
    have hfst : (τ₁.1 (u, b)).1 = partnerOf τ₁.1 u := by
      cases b
      · have hc := congrArg Prod.fst (DFunLike.congr_fun hcomm (u, true))
        simpa [Equiv.Perm.mul_apply, partnerOf] using hc.symm
      · rfl
    have hsnd : (τ₁.1 (u, b)).2 = if (τ₁.1 (u, true)).2 then b else !b := by
      cases b
      · have hc := congrArg Prod.snd (DFunLike.congr_fun hcomm (u, true))
        simp only [Equiv.Perm.mul_apply, tau0_apply, Bool.not_true] at hc
        cases hvb : (τ₁.1 (u, true)).2 <;> [rw [hvb] at hc; rw [hvb] at hc] <;>
          simpa using hc.symm
      · cases hvb : (τ₁.1 (u, true)).2 <;> rfl
    change mkLocallyOrientablePerm π t (u, b) = τ₁.1 (u, b)
    apply Prod.ext
    · change π.1 u = (τ₁.1 (u, b)).1; rw [hπ_apply u, hfst]
    · change (if twistBit π t u then b else !b) = (τ₁.1 (u, b)).2; rw [htw_eq, hsnd]

private noncomputable def locallyOrientableEquivSumRibbonGraphs {n : ℕ} (hn : 0 < n) :
    LocallyOrientableRibbonGraph n ≃
      (Σ g : Fin (n / 4 + 1), orientableRibbonGraphs g.1 n) ⊕
      (Σ k : Fin (n / 2 + 1), nonorientableRibbonGraphs k.1 n) where
  toFun τ₁ :=
    if htw : ∃ a : Fin n, (τ₁.1 (a, true)).2 = true then
      let k := (ribbonSurfaceModel τ₁.2).genus
      have hk_mem : τ₁.1 ∈ nonorientableRibbonGraphs k n :=
        (genus_ribbonSurfaceModel_nonorientable τ₁.2 htw).2.2.2.mp rfl
      have hcnt : TauCeti.orbitCount (tau2 n * τ₁.1) + 2 * k = n + 2 :=
        ((mem_nonorientableRibbonGraphs_iff).mp hk_mem).2.2.2.2
      have hface : 2 * Fintype.card (MapFace τ₁.1 (tau2 n)) =
          TauCeti.orbitCount (tau2 n * τ₁.1) :=
        PairOrbit.two_mul_card_of_isPerfectMatching τ₁.2.2.2.1 (isPerfectMatching_tau2 n)
      have _ : NeZero n := ⟨hn.ne'⟩
      have hface_pos : 0 < Fintype.card (MapFace τ₁.1 (tau2 n)) := Fintype.card_pos
      Sum.inr ⟨⟨k, by omega⟩, ⟨τ₁.1, hk_mem⟩⟩
    else
      Sum.inl (perfectMatchingEquivSigmaOrientable hn
        (partnerMatching τ₁.2.2.2.1 τ₁.2.2.2.2.1 τ₁.2.2.2.2.2))
  invFun := fun
    | Sum.inl ⟨_, ⟨π, hπ⟩⟩ =>
      ⟨embedOrientable π, isLocallyOrientableRibbonGraph_embedOrientable hn hπ.1⟩
    | Sum.inr ⟨_, ⟨τ₁, hτ₁⟩⟩ =>
      ⟨τ₁, isLocallyOrientableRibbonGraph_of_mem_nonorientable hτ₁⟩
  left_inv τ₁ := by
    by_cases htw : ∃ a : Fin n, (τ₁.1 (a, true)).2 = true
    · simp [htw]
    · simp only [htw, ↓reduceDIte]
      have hno : ∀ a : Fin n, (τ₁.1 (a, true)).2 = false := fun a ↦ by
        cases hb : (τ₁.1 (a, true)).2 <;> [rfl; exact absurd ⟨a, hb⟩ htw]
      let π := partnerMatching τ₁.2.2.2.1 τ₁.2.2.2.2.1 τ₁.2.2.2.2.2
      have hπ_apply : ∀ u : Fin n, π.1 u = partnerOf τ₁.1 u :=
        partnerMatching_apply τ₁.2.2.2.1 τ₁.2.2.2.2.1 τ₁.2.2.2.2.2
      apply Subtype.ext; refine Equiv.ext fun ⟨u, b⟩ ↦ ?_
      change embedOrientable π.1 (u, b) = τ₁.1 (u, b)
      cases b
      · have hc := DFunLike.congr_fun τ₁.2.2.2.2.1 (u, true)
        have hfalse : τ₁.1 (u, false) = (partnerOf τ₁.1 u, true) := by
          have h1 : τ₁.1 (u, true) = (partnerOf τ₁.1 u, false) := Prod.ext rfl (hno u)
          simpa [Equiv.Perm.mul_apply, h1] using hc.symm
        rw [embedOrientable_apply, hπ_apply u, hfalse]; rfl
      · rw [embedOrientable_apply, hπ_apply u]; exact Prod.ext rfl (hno u).symm
  right_inv x := by
    rcases x with ⟨⟨g, hg⟩, ⟨π, hπ⟩⟩ | ⟨⟨k, hk⟩, ⟨τ₁, hτ₁⟩⟩
    · dsimp only
      have hntw : ¬ ∃ a : Fin n, (embedOrientable π (a, true)).2 = true := by simp
      simp only [hntw, ↓reduceDIte]
      have hloc := isLocallyOrientableRibbonGraph_embedOrientable hn hπ.1
      let π' := partnerMatching hloc.2.2.1 hloc.2.2.2.1 hloc.2.2.2.2
      have hpm_eq : π' = ⟨π, hπ.1⟩ := TauCeti.PerfectMatching.ext_of_eqOn (s := Set.univ)
        (fun _ ha ↦ (ha trivial).elim) fun u _ ↦ by rw [partnerMatching_apply]; rfl
      exact congrArg Sum.inl ((congrArg (perfectMatchingEquivSigmaOrientable hn) hpm_eq).trans
        ((perfectMatchingEquivSigmaOrientable hn).right_inv ⟨⟨g, hg⟩, ⟨π, hπ⟩⟩))
    · dsimp only
      have htw : ∃ a : Fin n, (τ₁ (a, true)).2 = true :=
        ((mem_nonorientableRibbonGraphs_iff).mp hτ₁).2.2.2.1
      simp only [htw, ↓reduceDIte]
      let hloc := isLocallyOrientableRibbonGraph_of_mem_nonorientable hτ₁
      have hgen : (ribbonSurfaceModel hloc).genus = k :=
        (genus_ribbonSurfaceModel_nonorientable hloc htw).2.2.2.mpr hτ₁
      exact congrArg Sum.inr
        (sigma_fin_subtype_ext (P := fun m ↦ nonorientableRibbonGraphs m n) hgen rfl)

private lemma sum_range_two_mul_eq_sum_range_even (n : ℕ) (f : ℕ → ℝ) :
    (∑ g ∈ Finset.range (n / 4 + 1), f (2 * g)) =
      ∑ k ∈ Finset.range (n / 2 + 1), if Even k then f k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ ↦ 2 * g) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hg; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, even_two_mul g⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hk; obtain ⟨g, rfl⟩ := hk.2
    exact ⟨g, Finset.mem_range.mpr (by omega), by ring⟩

private lemma inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (N m d c : ℕ) (hm : 0 < m) (s : Finset ℕ) (f : ℕ → 𝕜) (hs : ∀ k ∈ s, d * k ≤ m) :
    (c : 𝕜)⁻¹ ^ m * ∑ k ∈ s, (N : 𝕜) ^ (m + 1 - d * k) * f k =
      ((N : 𝕜) / (c : 𝕜)) ^ m * ∑ k ∈ s, (N : 𝕜) ^ (1 - (d : ℤ) * k) * f k := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, zero_div, zero_pow hm.ne', zero_mul]; rw [mul_eq_zero]; right
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hexp : m + 1 - d * k ≠ 0 := by have := hs k hk; omega
      simp [zero_pow hexp]
  · have hNk : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [div_pow, inv_pow, div_eq_mul_inv, mul_comm ((N : 𝕜) ^ m), mul_assoc]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdk : d * k ≤ m + 1 := (hs k hk).trans (Nat.le_succ m)
    have hexp : ((m : ℤ) + (1 - (d : ℤ) * (k : ℤ))) = (m + 1 - d * k : ℕ) := by omega
    have hNpow : (N : 𝕜) ^ m * (N : 𝕜) ^ (1 - (d : ℤ) * (k : ℤ)) = (N : 𝕜) ^ (m + 1 - d * k) := by
      rw [← zpow_natCast (N : 𝕜) m, ← zpow_add₀ hNk, hexp, zpow_natCast]
    rw [← mul_assoc ((N : 𝕜) ^ m), hNpow]

private lemma isBigO_sum_mul_zpow {𝕜 : Type*} [NormedField 𝕜]
    (hcast : ∀ N : ℕ, ‖(N : 𝕜)‖ = (N : ℝ)) (s : Finset ℕ) (c : ℕ → 𝕜) (e : ℕ → ℤ)
    (p m₀ : ℤ) (hm : ∀ k ∈ s, m₀ ≤ e k) {f : ℕ → 𝕜}
    (hf : ∀ N : ℕ, 1 ≤ N → f N = ∑ k ∈ s, c k * (N : 𝕜) ^ (p - e k)) :
    f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (p - m₀) := by
  refine Asymptotics.IsBigO.of_bound (∑ k ∈ s, ‖c k‖) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [hf N hN, Real.norm_of_nonneg (zpow_nonneg hN_pos.le _), Finset.sum_mul]
  refine (norm_sum_le s fun k ↦ c k * (N : 𝕜) ^ (p - e k)).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [norm_mul, norm_zpow, hcast N]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hN_ge1 (by linarith [hm k hk]))
    (norm_nonneg _)

private lemma isBigO_div_pow_mul_sum_zpow {𝕜 : Type*} [NormedField 𝕜] [CharZero 𝕜]
    (hcast : ∀ N : ℕ, ‖(N : 𝕜)‖ = (N : ℝ)) (m c : ℕ) (s : Finset ℕ) (coeff : ℕ → 𝕜)
    (e : ℕ → ℤ) (m₀ : ℤ) (hm : ∀ k ∈ s, m₀ ≤ e k) {f : ℕ → 𝕜}
    (hf : ∀ N : ℕ, 1 ≤ N →
      f N = ((N : 𝕜) / (c : 𝕜)) ^ m * ∑ k ∈ s, (N : 𝕜) ^ (1 - e k) * coeff k) :
    f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ ((m : ℤ) + 1 - m₀) := by
  refine isBigO_sum_mul_zpow hcast s (fun k ↦ (c : 𝕜)⁻¹ ^ m * coeff k) e ((m : ℤ) + 1) m₀ hm
    fun N hN ↦ ?_
  have hNk : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hf N hN, div_pow, inv_pow, div_eq_mul_inv, mul_comm ((N : 𝕜) ^ m), mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (N : 𝕜) ^ (m : ℤ) * (N : 𝕜) ^ (1 - e k) = (N : 𝕜) ^ (((m : ℤ) + 1) - e k) := by
    rw [← zpow_add₀ hNk]; ring_nf
  rw [← zpow_natCast (N : 𝕜) m]
  calc
    ((c : 𝕜) ^ m)⁻¹ * ((N : 𝕜) ^ (m : ℤ) * ((N : 𝕜) ^ (1 - e k) * coeff k))
      = ((c : 𝕜) ^ m)⁻¹ * coeff k * ((N : 𝕜) ^ (m : ℤ) * (N : 𝕜) ^ (1 - e k)) := by ring
    _ = ((c : 𝕜) ^ m)⁻¹ * coeff k * (N : 𝕜) ^ (((m : ℤ) + 1) - e k) := by rw [hpow]

private lemma ite_mul_ite_one_zero {R : Type*} [MulZeroOneClass R] (P Q : Prop)
    [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

end Helpers

/-! ### 2. GOE Moments, Genus Expansion, and Order `1/N` and `1/N²` Expansions -/

section GOEMoments

/-- The `n`-th spectral moment `𝔼 Tr(H ^ n)` of an `N × N` GOE matrix. -/
noncomputable def goeMoment (N n : ℕ) : ℝ :=
  ∫ H : Matrix (Fin N) (Fin N) ℝ, (H ^ n).trace ∂(goeMeasure N)

/-- Definitional formula for `goeMoment`. -/
theorem goeMoment_def (N n : ℕ) :
    goeMoment N n = ∫ H : Matrix (Fin N) (Fin N) ℝ, (H ^ n).trace ∂(goeMeasure N) := by
  rfl

/-- At `n = 0`, the GOE trace moment equals `N`. -/
@[simp]
theorem goeMoment_zero (N : ℕ) : goeMoment N 0 = N := by
  rw [goeMoment_def]
  simp [Matrix.trace_one, integral_const]

/-- Odd GOE trace moments vanish identically. -/
theorem goeMoment_of_odd {N n : ℕ} (hn : Odd n) : goeMoment N n = 0 := by
  rw [goeMoment_def]
  simp_rw [Matrix.trace_pow_eq_sum_prod _ hn.pos.ne']
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_goe_entry N Finset.univ i (fun u ↦ i (finRotate n u))]
  exact Finset.sum_eq_zero fun i _ ↦
    integral_prod_goe_entry_of_odd hn i (fun u ↦ i (finRotate n u))

/-- For `0 < n`, the GOE trace moment expands over locally orientable ribbon graphs `τ₁` on
`Fin n × Bool` weighted by `N ^ Fintype.card (MapFace τ₁ (tau2 n))`. -/
theorem goeMoment_eq_sum_locallyOrientable {N n : ℕ} (hn : 0 < n) :
    goeMoment N n = (4 : ℝ)⁻¹ ^ (n / 2) *
      ∑ τ₁ : LocallyOrientableRibbonGraph n,
        (N : ℝ) ^ Fintype.card (MapFace τ₁.1 (tau2 n)) := by
  classical
  rw [goeMoment_def]
  simp_rw [Matrix.trace_pow_eq_sum_prod _ hn.ne']
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_prod_goe_entry N Finset.univ i (fun u ↦ i (finRotate n u))]
  simp_rw [integral_prod_goe_entry_rotate, ← Finset.mul_sum]
  congr 1
  have hswap : ∀ (i : Fin n → Fin N) (π : TauCeti.PerfectMatching (Fin n)),
      (∏ u ∈ Finset.univ.filter fun u : Fin n ↦ u < π.1 u,
        ((if i u = i (finRotate n (π.1 u)) ∧ i (finRotate n u) = i (π.1 u) then (1 : ℝ) else 0) +
         (if i u = i (π.1 u) ∧ i (finRotate n u) = i (finRotate n (π.1 u)) then 1 else 0))) =
      ∑ t : {t : Finset (Fin n) //
          t ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).powerset},
        if ∀ p : Fin n × Bool,
            i (vertexIdx n (mkLocallyOrientablePerm π t.1 p)) = i (vertexIdx n p)
        then (1 : ℝ) else 0 := fun i π ↦ by
    let s := Finset.univ.filter fun u : Fin n ↦ u < π.1 u
    have hcomm : (∏ u ∈ s,
        ((if i u = i (finRotate n (π.1 u)) ∧ i (finRotate n u) = i (π.1 u) then (1 : ℝ) else 0) +
         (if i u = i (π.1 u) ∧ i (finRotate n u) = i (finRotate n (π.1 u)) then 1 else 0))) =
        ∏ u ∈ s,
          ((if i u = i (π.1 u) ∧ i (finRotate n u) = i (finRotate n (π.1 u))
              then (1 : ℝ) else 0) +
           (if i u = i (finRotate n (π.1 u)) ∧ i (finRotate n u) = i (π.1 u) then 1 else 0)) :=
      Finset.prod_congr rfl fun u _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add, ← Finset.sum_coe_sort (s.powerset)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [prod_ite_one_zero, prod_ite_one_zero, ite_mul_ite_one_zero]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact (forall_vertexIdx_mkLocallyOrientablePerm_iff π (Finset.mem_powerset.mp t.2) i).symm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hsigma :
      (∑ π : TauCeti.PerfectMatching (Fin n),
        ∑ i : Fin n → Fin N,
          ∑ t : {t : Finset (Fin n) //
              t ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).powerset},
            if ∀ p : Fin n × Bool,
                i (vertexIdx n (mkLocallyOrientablePerm π t.1 p)) = i (vertexIdx n p)
            then (1 : ℝ) else 0) =
      ∑ x : Σ π : TauCeti.PerfectMatching (Fin n),
          {t : Finset (Fin n) // t ∈ (Finset.univ.filter fun u : Fin n ↦ u < π.1 u).powerset},
        ∑ i : Fin n → Fin N,
          if ∀ p : Fin n × Bool,
              i (vertexIdx n (mkLocallyOrientablePerm x.1 x.2.1 p)) = i (vertexIdx n p)
          then (1 : ℝ) else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_comm
  rw [hsigma]
  refine Fintype.sum_equiv (matchingTwistEquivLocallyOrientable hn) _ _ fun x ↦ ?_
  exact sum_ite_forall_vertexIdx_eq_pow_card_mapFace N n (mkLocallyOrientablePerm x.1 x.2.1)

/-- Polynomial genus expansion of GOE moments (valid for all `N : ℕ` including `N = 0` whenever
`0 < n` and `n` is even). -/
theorem goeMoment_eq_sum_ribbonGraphs {N n : ℕ} (hn : 0 < n) (heven : Even n) :
    goeMoment N n = (4 : ℝ)⁻¹ ^ (n / 2) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        (N : ℝ) ^ (n / 2 + 1 - k) *
          ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
            (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) := by
  classical
  rw [goeMoment_eq_sum_locallyOrientable hn]
  congr 1
  rw [Fintype.sum_equiv (locallyOrientableEquivSumRibbonGraphs hn) _
    (Sum.elim
      (fun x ↦ (N : ℝ) ^ Fintype.card (MapFace (embedOrientable x.2.1) (tau2 n)))
      (fun y ↦ (N : ℝ) ^ Fintype.card (MapFace y.2.1 (tau2 n))))
    fun τ₁ ↦ by
      rcases h : locallyOrientableEquivSumRibbonGraphs hn τ₁ with x | y
      · have hτ : τ₁ = (locallyOrientableEquivSumRibbonGraphs hn).symm (Sum.inl x) :=
          (locallyOrientableEquivSumRibbonGraphs hn).eq_symm_apply.mpr h
        rw [hτ]
        rfl
      · have hτ : τ₁ = (locallyOrientableEquivSumRibbonGraphs hn).symm (Sum.inr y) :=
          (locallyOrientableEquivSumRibbonGraphs hn).eq_symm_apply.mpr h
        rw [hτ]
        rfl]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (n := n / 4 + 1) fun g ↦
      ∑ x : orientableRibbonGraphs g n,
        (N : ℝ) ^ Fintype.card (MapFace (embedOrientable x.1) (tau2 n)),
    Fin.sum_univ_eq_sum_range (n := n / 2 + 1) fun k ↦
      ∑ y : nonorientableRibbonGraphs k n, (N : ℝ) ^ Fintype.card (MapFace y.1 (tau2 n))]
  have hori : (∑ g ∈ Finset.range (n / 4 + 1),
      ∑ x : orientableRibbonGraphs g n,
        (N : ℝ) ^ Fintype.card (MapFace (embedOrientable x.1) (tau2 n))) =
      ∑ g ∈ Finset.range (n / 4 + 1),
        (N : ℝ) ^ (n / 2 + 1 - 2 * g) * (Fintype.card (orientableRibbonGraphs g n) : ℝ) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_le : 2 * g ≤ n / 2 := by rw [Finset.mem_range] at hg; omega
    have hterm : ∀ x : orientableRibbonGraphs g n,
        (N : ℝ) ^ Fintype.card (MapFace (embedOrientable x.1) (tau2 n)) =
          (N : ℝ) ^ (n / 2 + 1 - 2 * g) := fun x ↦ by
      have h2 := PairOrbit.two_mul_card_of_isPerfectMatching
        ((isPerfectMatching_embedOrientable_iff x.1).mpr x.2.1.involutive)
        (isPerfectMatching_tau2 n)
      have horb := orbitCount_tau2_mul_embedOrientable x.2.1
      have hcnt := (mem_orientableRibbonGraphs_iff_sub (by omega)).mp x.2 |>.2
      change 2 * Fintype.card (MapFace (embedOrientable x.1) (tau2 n)) =
        TauCeti.orbitCount (tau2 n * embedOrientable x.1) at h2
      rw [horb, hcnt] at h2
      rw [show Fintype.card (MapFace (embedOrientable x.1) (tau2 n)) = n / 2 + 1 - 2 * g by omega]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hnonori : (∑ k ∈ Finset.range (n / 2 + 1),
      ∑ y : nonorientableRibbonGraphs k n, (N : ℝ) ^ Fintype.card (MapFace y.1 (tau2 n))) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (N : ℝ) ^ (n / 2 + 1 - k) * (Fintype.card (nonorientableRibbonGraphs k n) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n / 2 := by rw [Finset.mem_range] at hk; omega
    have hterm : ∀ y : nonorientableRibbonGraphs k n,
        (N : ℝ) ^ Fintype.card (MapFace y.1 (tau2 n)) = (N : ℝ) ^ (n / 2 + 1 - k) := fun y ↦ by
      have hy := (mem_nonorientableRibbonGraphs_iff).mp y.2
      have h2 := PairOrbit.two_mul_card_of_isPerfectMatching hy.1 (isPerfectMatching_tau2 n)
      have hcnt := hy.2.2.2.2
      change 2 * Fintype.card (MapFace y.1 (tau2 n)) = TauCeti.orbitCount (tau2 n * y.1) at h2
      have hm2 : n = 2 * (n / 2) := by obtain ⟨m, rfl⟩ := heven; omega
      rw [show Fintype.card (MapFace y.1 (tau2 n)) = n / 2 + 1 - k by omega]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hori_even : (∑ g ∈ Finset.range (n / 4 + 1),
      (N : ℝ) ^ (n / 2 + 1 - 2 * g) * (Fintype.card (orientableRibbonGraphs g n) : ℝ)) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        if Even k then
          (N : ℝ) ^ (n / 2 + 1 - k) * (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ)
        else 0 := by
    rw [← sum_range_two_mul_eq_sum_range_even]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [show 2 * g / 2 = g by omega]
  rw [hori, hnonori, hori_even, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [mul_add]
  · ring

/-- GOE moment genus expansion in Laurent form: for even `n > 0` and any `N : ℕ`,
`goeMoment N n = (N / 4) ^ (n / 2) * ∑ k ≤ n / 2, N ^ (1 - k) * (|a_{k/2}(n)|χ_{2∣k} + |b_k(n)|)`.
-/
theorem goeMoment_genus_expansion {N n : ℕ} (hn : 0 < n) (heven : Even n) :
    goeMoment N n = ((N : ℝ) / 4) ^ (n / 2) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        (N : ℝ) ^ (1 - (k : ℤ)) *
          ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
            (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) := by
  rw [goeMoment_eq_sum_ribbonGraphs hn heven]
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  simpa using inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow (𝕜 := ℝ) N (n / 2) 1 4 hm
    (Finset.range (n / 2 + 1))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    fun k hk ↦ by rw [Finset.mem_range] at hk; omega

private lemma four_pow_half_eq_two_pow {n : ℕ} (heven : Even n) :
    (4 : ℝ) ^ (n / 2) = (2 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := heven
  rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega, pow_mul]
  norm_num

private lemma goe_coeff_zero {n : ℕ} (hn : 0 < n) (heven : Even n) :
    ((if Even 0 then (Fintype.card (orientableRibbonGraphs (0 / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs 0 n) : ℝ)) = (catalan (n / 2) : ℝ) := by
  have hemp : Fintype.card (nonorientableRibbonGraphs 0 n) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨τ₁, hτ₁⟩ ↦ ?_⟩
    rw [nonorientableRibbonGraphs_zero_eq_empty] at hτ₁
    exact hτ₁
  simp [hemp, card_orientableRibbonGraphs_zero hn heven]

private lemma goe_coeff_one (n : ℕ) :
    ((if Even 1 then (Fintype.card (orientableRibbonGraphs (1 / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs 1 n) : ℝ)) =
      (Fintype.card (ncPairingSymAnnular n) : ℝ) := by
  simp [Nat.not_even_one, card_nonorientableRibbonGraphs_one n]

private lemma goe_coeff_two (n : ℕ) :
    ((if Even 2 then (Fintype.card (orientableRibbonGraphs (2 / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs 2 n) : ℝ)) =
      (Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ) := by
  simp [even_two, card_orientableRibbonGraphs_one n, card_nonorientableRibbonGraphs_two n]

/-- Exact `1/N` decomposition of the GOE moment in terms of the Catalan leading term and symmetric
non-crossing annular pairings `ncPairingSymAnnular n` (for even `n > 0`). -/
theorem goeMoment_eq_catalan_add_symAnnular_add_remainder {N n : ℕ}
    (hn : 0 < n) (heven : Even n) :
    goeMoment N n =
      (catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
      (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2) +
      ((N : ℝ) / 4) ^ (n / 2) *
        ∑ k ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
          (N : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
              (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) := by
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have h0 : 0 ∈ Finset.range (n / 2 + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (n / 2 + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hfilt : ((Finset.range (n / 2 + 1)).erase 0).erase 1 =
      (Finset.range (n / 2 + 1)).filter (2 ≤ ·) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    omega
  rw [goeMoment_eq_sum_ribbonGraphs hn heven, ← Finset.add_sum_erase _ _ h0,
    ← Finset.add_sum_erase _ _ h1, hfilt, add_assoc]
  rw [mul_add ((4 : ℝ)⁻¹ ^ (n / 2)), mul_add ((4 : ℝ)⁻¹ ^ (n / 2)), ← add_assoc]
  have h0_val : (4 : ℝ)⁻¹ ^ (n / 2) * ((N : ℝ) ^ (n / 2 + 1 - 0) *
      ((if Even 0 then (Fintype.card (orientableRibbonGraphs (0 / 2) n) : ℝ) else 0) +
        (Fintype.card (nonorientableRibbonGraphs 0 n) : ℝ))) =
      (catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) := by
    rw [goe_coeff_zero hn heven, Nat.sub_zero, inv_pow, four_pow_half_eq_two_pow heven,
      div_eq_mul_inv]
    ring
  have h1_val : (4 : ℝ)⁻¹ ^ (n / 2) * ((N : ℝ) ^ (n / 2 + 1 - 1) *
      ((if Even 1 then (Fintype.card (orientableRibbonGraphs (1 / 2) n) : ℝ) else 0) +
        (Fintype.card (nonorientableRibbonGraphs 1 n) : ℝ))) =
      (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2) := by
    rw [goe_coeff_one n, Nat.add_sub_cancel, inv_pow, four_pow_half_eq_two_pow heven,
      div_eq_mul_inv]
    ring
  have hrem := inv_pow_mul_sum_nat_sub_eq_div_pow_mul_sum_zpow (𝕜 := ℝ) N (n / 2) 1 4 hm
    ((Finset.range (n / 2 + 1)).filter (2 ≤ ·))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    fun k hk ↦ by have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
  simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at hrem
  rw [h0_val, h1_val, hrem, ← add_assoc]

/-- Unscaled `1/N` GOE asymptotic: subtracting the leading Catalan and symmetric annular terms
leaves `O(N ^ (n / 2 - 1))`. -/
theorem isBigO_goeMoment_sub_order_one {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      goeMoment N n -
        ((catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
         (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n *
           (N : ℝ) ^ (n / 2))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n / 2 : ℤ) - 1) := by
  have h := isBigO_div_pow_mul_sum_zpow (𝕜 := ℝ) (fun N ↦ Real.norm_natCast N)
    (n / 2) 4 ((Finset.range (n / 2 + 1)).filter (2 ≤ ·))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    (fun k ↦ (k : ℤ)) 2
    (fun k hk ↦ by have hk2 := (Finset.mem_filter.mp hk).2; omega)
    (f := fun N : ℕ ↦
      goeMoment N n -
        ((catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
         (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2)))
    fun N _ ↦ by
      rw [goeMoment_eq_catalan_add_symAnnular_add_remainder hn heven, add_sub_cancel_left,
        Nat.cast_ofNat]
  simpa [show ((n / 2 : ℤ) + 1 - 2) = (n / 2 : ℤ) - 1 by omega] using h

/-- Exact `1/N²` decomposition of the unscaled GOE moment in terms of Catalan, symmetric annular,
toroidal, and Klein bottle pairings (for even `n > 0`). -/
theorem goeMoment_eq_catalan_add_symAnnular_add_torus_klein_add_remainder {N n : ℕ}
    (hn : 0 < n) (heven : Even n) :
    goeMoment N n =
      (catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
      (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2) +
      ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
        (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 - 1) +
      ((N : ℝ) / 4) ^ (n / 2) *
        ∑ k ∈ (Finset.range (n / 2 + 1)).filter (3 ≤ ·),
          (N : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
              (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) := by
  have hm : 0 < n / 2 := by obtain ⟨m, rfl⟩ := heven; omega
  have hsplit2 :
      (∑ k ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
          (N : ℝ) ^ (1 - (k : ℤ)) *
            ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
              (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))) =
        (N : ℝ) ^ (1 - (2 : ℤ)) *
            ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) +
          ∑ k ∈ (Finset.range (n / 2 + 1)).filter (3 ≤ ·),
            (N : ℝ) ^ (1 - (k : ℤ)) *
              ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
                (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) := by
    rcases eq_or_ne n 2 with rfl | hn2
    · have hf2 : (Finset.range (2 / 2 + 1)).filter (2 ≤ ·) = ∅ := by decide
      have hf3 : (Finset.range (2 / 2 + 1)).filter (3 ≤ ·) = ∅ := by decide
      rw [hf2, hf3, card_ncTorusPairing_two, card_ncKleinPairing_two]
      simp
    · have hge4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
      have h2 : 2 ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩
      have hfilt : ((Finset.range (n / 2 + 1)).filter (2 ≤ ·)).erase 2 =
          (Finset.range (n / 2 + 1)).filter (3 ≤ ·) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.add_sum_erase _ _ h2, hfilt, goe_coeff_two n, Nat.cast_ofNat]
  rw [goeMoment_eq_catalan_add_symAnnular_add_remainder hn heven, hsplit2, mul_add, ← add_assoc]
  have hterm2 :
      ((N : ℝ) / 4) ^ (n / 2) *
          ((N : ℝ) ^ (1 - (2 : ℤ)) *
            ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ))) =
        ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
          (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 - 1) := by
    rcases eq_or_ne N 0 with rfl | hN
    · have hm_ne : n / 2 ≠ 0 := hm.ne'
      rcases eq_or_ne n 2 with rfl | hn2
      · rw [card_ncTorusPairing_two, card_ncKleinPairing_two]; simp
      · have hsub_ne : n / 2 - 1 ≠ 0 := by obtain ⟨m, rfl⟩ := heven; omega
        simp [zero_pow hm_ne, zero_pow hsub_ne]
    · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [div_pow, four_pow_half_eq_two_pow heven]
      have hexp : (N : ℝ) ^ (n / 2) * (N : ℝ) ^ (1 - (2 : ℤ)) = (N : ℝ) ^ (n / 2 - 1) := by
        have h1 : (((n / 2 : ℕ) : ℤ) + (1 - 2)) = (n / 2 - 1 : ℕ) := by omega
        rw [← zpow_natCast (N : ℝ) (n / 2), ← zpow_add₀ hNr, h1, zpow_natCast]
      calc
        (N : ℝ) ^ (n / 2) / (2 : ℝ) ^ n * ((N : ℝ) ^ (1 - (2 : ℤ)) *
            ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)))
          = ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
              (2 : ℝ) ^ n * ((N : ℝ) ^ (n / 2) * (N : ℝ) ^ (1 - (2 : ℤ))) := by ring
        _ = ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
              (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 - 1) := by rw [hexp]
  rw [hterm2]

/-- Unscaled `1/N²` GOE asymptotic: subtracting the genus `≤ 1` (Euler genus `≤ 2`) terms leaves
`O(N ^ (n / 2 - 2))`. -/
theorem isBigO_goeMoment_sub_order_two {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      goeMoment N n -
        ((catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
         (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2) +
         ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
           (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 - 1))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ((n / 2 : ℤ) - 2) := by
  have h := isBigO_div_pow_mul_sum_zpow (𝕜 := ℝ) (fun N ↦ Real.norm_natCast N)
    (n / 2) 4 ((Finset.range (n / 2 + 1)).filter (3 ≤ ·))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    (fun k ↦ (k : ℤ)) 3
    (fun k hk ↦ by have hk3 := (Finset.mem_filter.mp hk).2; omega)
    (f := fun N : ℕ ↦
      goeMoment N n -
        ((catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1) +
         (Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2) +
         ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
           (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 - 1)))
    fun N _ ↦ by
      rw [goeMoment_eq_catalan_add_symAnnular_add_torus_klein_add_remainder hn heven,
        add_sub_cancel_left, Nat.cast_ofNat]
  simpa [show ((n / 2 : ℤ) + 1 - 3) = (n / 2 : ℤ) - 2 by omega] using h

private lemma normalized_scaled_goeMoment_eq_order_one {N n : ℕ} (hN : N ≠ 0) (hn : 0 < n)
    (heven : Even n) :
    (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
        (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) =
      (catalan (n / 2) : ℝ) +
        (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) +
        ∑ k ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
          ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
            (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) / (N : ℝ) ^ k := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have htrace : ∀ H : Matrix (Fin N) (Fin N) ℝ,
      (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace =
        (2 / Real.sqrt (N : ℝ)) ^ n * (H ^ n).trace := fun H ↦ by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  have hm2 : n = 2 * (n / 2) := by obtain ⟨m, rfl⟩ := heven; omega
  have hc_pow : (2 / Real.sqrt (N : ℝ)) ^ n = (4 / (N : ℝ)) ^ (n / 2) := by
    conv_lhs => rw [hm2, pow_mul]
    have hsq : (2 / Real.sqrt (N : ℝ)) ^ 2 = 4 / (N : ℝ) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      norm_num
    rw [hsq]
  simp_rw [htrace, integral_const_mul, ← goeMoment_def, hc_pow]
  rw [goeMoment_eq_catalan_add_symAnnular_add_remainder hn heven]
  have hcancel : (4 / (N : ℝ)) ^ (n / 2) * ((N : ℝ) / 4) ^ (n / 2) = 1 := by
    rw [← mul_pow]
    have h1 : (4 / (N : ℝ)) * ((N : ℝ) / 4) = 1 := by field_simp [hNr]
    rw [h1, one_pow]
  have hpow0 : (N : ℝ)⁻¹ * ((4 / (N : ℝ)) ^ (n / 2) *
      ((catalan (n / 2) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2 + 1))) =
      (catalan (n / 2) : ℝ) := by
    rw [pow_succ, div_pow, ← four_pow_half_eq_two_pow heven]
    field_simp [hNr]
  have hpow1 : (N : ℝ)⁻¹ * ((4 / (N : ℝ)) ^ (n / 2) *
      ((Fintype.card (ncPairingSymAnnular n) : ℝ) / (2 : ℝ) ^ n * (N : ℝ) ^ (n / 2))) =
      (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) := by
    rw [div_pow, ← four_pow_half_eq_two_pow heven]
    field_simp [hNr]
  have hpow_rem : (N : ℝ)⁻¹ * ((4 / (N : ℝ)) ^ (n / 2) * (((N : ℝ) / 4) ^ (n / 2) *
      ∑ k ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
        (N : ℝ) ^ (1 - (k : ℤ)) *
          ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
            (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)))) =
      ∑ k ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·),
        ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
          (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) / (N : ℝ) ^ k := by
    rw [← mul_assoc ((4 / (N : ℝ)) ^ (n / 2)), hcancel, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hNr]
    have hexp : (-1 : ℤ) + (1 - (k : ℤ)) = -(k : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [mul_add ((4 / (N : ℝ)) ^ (n / 2)), mul_add ((4 / (N : ℝ)) ^ (n / 2)),
    mul_add ((N : ℝ)⁻¹), mul_add ((N : ℝ)⁻¹), hpow0, hpow1, hpow_rem]

/-- Normalized trace of the scaled GOE matrix `(2 / √N) • H` for `N ≠ 0` and even `n > 0`,
splitting out the Catalan (`O(1)`), symmetric annular (`1/N`), and toroidal + Klein bottle
(`1/N²`) terms. -/
theorem normalized_scaled_goeMoment_eq {N n : ℕ} (hN : N ≠ 0) (hn : 0 < n) (heven : Even n) :
    (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
        (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) =
      (catalan (n / 2) : ℝ) +
        (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) +
        ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
          (N : ℝ) ^ 2 +
        ∑ k ∈ (Finset.range (n / 2 + 1)).filter (3 ≤ ·),
          ((if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
            (Fintype.card (nonorientableRibbonGraphs k n) : ℝ)) / (N : ℝ) ^ k := by
  rw [normalized_scaled_goeMoment_eq_order_one hN hn heven]
  rcases eq_or_ne n 2 with rfl | hn2
  · have hf2 : (Finset.range (2 / 2 + 1)).filter (2 ≤ ·) = ∅ := by decide
    have hf3 : (Finset.range (2 / 2 + 1)).filter (3 ≤ ·) = ∅ := by decide
    rw [hf2, hf3, card_ncTorusPairing_two, card_ncKleinPairing_two]
    simp
  · have hge4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    have h2 : 2 ∈ (Finset.range (n / 2 + 1)).filter (2 ≤ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩
    have hfilt : ((Finset.range (n / 2 + 1)).filter (2 ≤ ·)).erase 2 =
        (Finset.range (n / 2 + 1)).filter (3 ≤ ·) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.add_sum_erase _ _ h2, hfilt, goe_coeff_two n, ← add_assoc]

/-- Normalized scaled GOE `1/N` asymptotic: subtracting `|a₀(n)| + |NC₂^δ(n, -n)| / N` leaves
`O(N⁻²)`. -/
theorem isBigO_normalized_scaled_goeMoment_sub_order_one {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
          (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) -
        ((catalan (n / 2) : ℝ) +
          (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ))) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℤ) := by
  have h := isBigO_sum_mul_zpow (𝕜 := ℝ) (fun N ↦ Real.norm_natCast N)
    ((Finset.range (n / 2 + 1)).filter (2 ≤ ·))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    (fun k ↦ (k : ℤ)) 0 2
    (fun k hk ↦ by have hk2 := (Finset.mem_filter.mp hk).2; omega)
    (f := fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
          (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) -
        ((catalan (n / 2) : ℝ) +
          (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ)))
    fun N hN ↦ by
      rw [normalized_scaled_goeMoment_eq_order_one (by omega) hn heven, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_mul_inv, ← zpow_natCast (N : ℝ) k, ← zpow_neg, zero_sub]
  simpa using h

/-- Normalized scaled GOE `1/N²` asymptotic (sharp `O(N⁻³)` form): subtracting the leading, `1/N`,
and `1/N²` (`NC₂^T(n)` and `NC₂^K(n)`) terms leaves `O(N⁻³)`. -/
theorem isBigO_normalized_scaled_goeMoment_sub_order_two_cube {n : ℕ}
    (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
          (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) -
        ((catalan (n / 2) : ℝ) +
          (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) +
          ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
            (N : ℝ) ^ 2)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-3 : ℤ) := by
  have h := isBigO_sum_mul_zpow (𝕜 := ℝ) (fun N ↦ Real.norm_natCast N)
    ((Finset.range (n / 2 + 1)).filter (3 ≤ ·))
    (fun k ↦ (if Even k then (Fintype.card (orientableRibbonGraphs (k / 2) n) : ℝ) else 0) +
      (Fintype.card (nonorientableRibbonGraphs k n) : ℝ))
    (fun k ↦ (k : ℤ)) 0 3
    (fun k hk ↦ by have hk3 := (Finset.mem_filter.mp hk).2; omega)
    (f := fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
          (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) -
        ((catalan (n / 2) : ℝ) +
          (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) +
          ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
            (N : ℝ) ^ 2))
    fun N hN ↦ by
      rw [normalized_scaled_goeMoment_eq (by omega) hn heven, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_mul_inv, ← zpow_natCast (N : ℝ) k, ← zpow_neg, zero_sub]
  simpa using h

/-- Normalized scaled GOE `1/N²` asymptotic (`O(N⁻²)` form matching the source display):
subtracting the leading, `1/N`, and `1/N²` terms leaves `O(N⁻²)`. -/
theorem isBigO_normalized_scaled_goeMoment_sub_order_two {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∫ H : Matrix (Fin N) (Fin N) ℝ,
          (((2 / Real.sqrt (N : ℝ)) • H) ^ n).trace ∂(goeMeasure N) -
        ((catalan (n / 2) : ℝ) +
          (Fintype.card (ncPairingSymAnnular n) : ℝ) / (N : ℝ) +
          ((Fintype.card (ncTorusPairing n) : ℝ) + (Fintype.card (ncKleinPairing n) : ℝ)) /
            (N : ℝ) ^ 2)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℤ) := by
  refine (isBigO_normalized_scaled_goeMoment_sub_order_two_cube hn heven).trans ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_of_nonneg (zpow_nonneg hN_pos.le _),
    Real.norm_of_nonneg (zpow_nonneg hN_pos.le _), one_mul]
  exact zpow_le_zpow_right₀ hN_ge1 (by omega)

end GOEMoments

/-! ### 3. Concrete Second-Moment Benchmark (`n = 2`) -/

section Benchmarks

/-- Concrete GOE second-moment formula: `𝔼 Tr(H ^ 2) = (N ^ 2 + N) / 4`. -/
theorem goeMoment_two (N : ℕ) : goeMoment N 2 = ((N : ℝ) ^ 2 + (N : ℝ)) / 4 := by
  have hcard : Fintype.card (ncPairingSymAnnular 2) = 1 := by decide
  rw [goeMoment_eq_catalan_add_symAnnular_add_remainder (by decide : 0 < 2) even_two]
  have hfilt : (Finset.range (2 / 2 + 1)).filter (2 ≤ ·) = ∅ := by decide
  rw [hfilt, Finset.sum_empty, mul_zero, add_zero, hcard]
  norm_num [catalan]
  ring

end Benchmarks

end Papers.arxiv_2510_22308
