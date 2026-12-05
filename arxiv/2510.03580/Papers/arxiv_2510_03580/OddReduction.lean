module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.BinomialFormula
public import Papers.arxiv_2510_03580.PsiMap
public import Papers.arxiv_2510_03580.SubmaximalEquality

import Papers.arxiv_2510_03580.Enumeration

/-!
# Odd-Length Complement Bijection and Cardinal Reduction

Surjectivity and bijectivity of $\Psi_{m - p}$ on odd-length complements
$\APS(p, 1, 2r + 1) \setminus \APS(p, p, 2r + 1) \xrightarrow{\sim} \APS(m, 1, 2r + 1) \setminus
\APS(m, p, 2r + 1)$ under Section 3's standing divisibility $p \mid m$, together with the
alternating-sum cardinal reduction formulas to $m = p$, proved under standard Lean axioms.

## Main declarations

- `exists_psiFinsetLe_eq_of_mem_sdiff_odd`, `image_psiFinsetLe_sdiff_odd`,
  `image_psiFinset_sdiff_odd`, `card_apsAllFinset_le_of_le`.
- `card_apsComplexAllFinset_odd_add_eq`, `card_apsComplexFinset_odd_add_eq`,
  `card_apsComplexAllFinset_odd_eq`, `card_apsComplexAllFinset_odd_int_eq`,
  `apsAltSum_odd_sub_of_dvd`, `apsPositiveSum_odd_sub_of_dvd`.
- `card_apsComplexAllFinset_odd_int_eq_altSum`,
  `card_apsComplexAllFinset_odd_mul_int_eq_altSum`,
  `card_apsComplexFinset_odd_int_eq_altSum`,
  `odd_reduction_witness_four_two_three`, `odd_reduction_not_dvd_counterexample`.

## Source correspondence

Corresponds to Section 1 (lines 158–162) and Section 3 (`Arxiv.tex` lines 1001–1050;
`\label{prop:odd-reduction1}`, `\label{thm:odd-reduction}`, `\label{cor:reduction}`) of
`Arxiv.tex` (`arXiv:2510.03580`). Proposition `\label{prop:odd-reduction1}` and Theorem
`\label{thm:odd-reduction}` use Section 3's standing assumption $p \mid m$ from Remark 3.2 on
line 927; sharpness when $p \nmid m$ is demonstrated by `odd_reduction_not_dvd_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section OddComplementBijectionAndReduction

/-- Surjectivity of $\Psi_{m - p}$ on odd-length complements (`\label{prop:odd-reduction1}`,
`Arxiv.tex` lines 1001–1013): for `0 < m`, `0 < p`, and `p ∣ m`, every
$P \in \APS(m, 2r + 1) \setminus \APS(m, p, 2r + 1)$ is the image under `psiFinsetLe` of some
$P' \in \APS(p, 2r + 1) \setminus \APS(p, p, 2r + 1)$. -/
theorem exists_psiFinsetLe_eq_of_mem_sdiff_odd {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) {P : Finset (WreathElem m (2 * r + 1))}
    (hP : P ∈ apsAllFinset m (2 * r + 1) \ apsComplexAllFinset m p (2 * r + 1)) :
    ∃ P' ∈ apsAllFinset p (2 * r + 1) \ apsComplexAllFinset p p (2 * r + 1),
      psiFinsetLe (Nat.le_of_dvd hm hdvd) P' = P := by
  have hle : p ≤ m := Nat.le_of_dvd hm hdvd
  have hQexp := expOf_ge_sub_of_mem_sdiff_odd hm hp hle r hP
  rcases Finset.mem_sdiff.mp hP with ⟨hP_all, hP_not⟩
  have hP_filt : P ∈ (apsFinset m (2 * r + 1) r).filter (fun Q ↦ ∀ z ∈ Q, m - p ≤ z.expOf.val) := by
    rw [apsFinset_eq_apsAllFinset_of_le (by omega : (2 * r + 1 - 1) / 2 ≤ r)]
    exact Finset.mem_filter.mpr ⟨hP_all, hQexp⟩
  rw [← image_apsFinset_psiFinsetLe hp hle] at hP_filt
  rcases Finset.mem_image.mp hP_filt with ⟨P', hP'_aps, hP'_eq⟩
  have hP'_all : P' ∈ apsAllFinset p (2 * r + 1) :=
    apsFinset_subset_apsAllFinset p (2 * r + 1) r hP'_aps
  refine ⟨P', Finset.mem_sdiff.mpr ⟨hP'_all, fun hP'_c ↦ hP_not ?_⟩, hP'_eq⟩
  rcases mem_apsComplexAllFinset_iff.mp hP'_c with ⟨_, w', hdvd_w', hw'_pin⟩
  let w := EquivariantWreathPerm.psiPermLe hp hle w'
  have hw_pin : EquivariantWreathPerm.pin hm w = P := by
    rw [← hP'_eq, ← hw'_pin]
    exact EquivariantWreathPerm.pin_psiPermLe hp hle w'
  have hw_eps : epsilonSum hm w = epsilonSum hp w' + (2 * r + 1) * (m - p) :=
    EquivariantWreathPerm.epsilonSum_psiPermLe hp hle w'
  have hdvd_sub : p ∣ (2 * r + 1) * (m - p) :=
    dvd_mul_of_dvd_right (Nat.dvd_sub hdvd (dvd_refl p)) _
  exact mem_apsComplexAllFinset_iff.mpr ⟨hm, w, hw_eps ▸ dvd_add hdvd_w' hdvd_sub, hw_pin⟩

/-- Exact image bijection on odd-length complements (`\label{thm:odd-reduction}`, `Arxiv.tex`
lines 1017–1035): for `0 < m`, `0 < p`, and `p ∣ m`, `psiFinsetLe` maps
$\APS(p, 2r + 1) \setminus \APS(p, p, 2r + 1)$ bijectively onto
$\APS(m, 2r + 1) \setminus \APS(m, p, 2r + 1)$. -/
theorem image_psiFinsetLe_sdiff_odd {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m) (r : ℕ) :
    (apsAllFinset p (2 * r + 1) \ apsComplexAllFinset p p (2 * r + 1)).image
        (psiFinsetLe (Nat.le_of_dvd hm hdvd)) =
      apsAllFinset m (2 * r + 1) \ apsComplexAllFinset m p (2 * r + 1) := by
  have hle : p ≤ m := Nat.le_of_dvd hm hdvd
  apply Finset.Subset.antisymm
  · intro P hP_img
    rcases Finset.mem_image.mp hP_img with ⟨P', hP'_sdiff, rfl⟩
    rcases Finset.mem_sdiff.mp hP'_sdiff with ⟨hP'_all, hP'_not⟩
    refine Finset.mem_sdiff.mpr ⟨psiFinsetLe_mem_apsAllFinset hle hP'_all, fun hP_c ↦ hP'_not ?_⟩
    have hP'_le_r : P'.card ≤ r := by
      simpa using card_le_of_mem_apsAllFinset hP'_all
    have hP'_card_eq : P'.card = r := by
      by_contra hne
      have h2 : 2 * P'.card + 2 ≤ 2 * r + 1 := by omega
      rcases mem_apsAllFinset_iff.mp hP'_all with ⟨_, w₀, hw₀⟩
      have hmem_d : P' ∈ apsFinset p (2 * r + 1) P'.card :=
        mem_apsFinset_iff.mpr ⟨hp, le_rfl, w₀, hw₀⟩
      rw [← apsComplexFinset_eq_apsFinset hp (dvd_refl p) h2] at hmem_d
      exact False.elim (hP'_not (apsComplexFinset_subset_apsComplexAllFinset _ _ _ _ hmem_d))
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · have hP'_emp : P' = ∅ := Finset.card_eq_zero.mp hP'_card_eq
        subst hP'_emp
        exact False.elim (hP'_not
          (apsComplexFinset_subset_apsComplexAllFinset _ _ _ 0 (empty_mem_apsComplexFinset hp)))
      · exact hpos
    have hP_card_eq : (psiFinsetLe hle P').card = r := by
      rw [card_psiFinsetLe, hP'_card_eq]
    rcases mem_apsComplexAllFinset_iff.mp hP_c with ⟨_, w, hdvd_w, hw_pin⟩
    let S := Finset.univ.filter (EquivariantWreathPerm.IsPeakAt hm w)
    have hinj : Function.Injective fun k : Fin (2 * r + 1) ↦ w.1 (WreathElem.baseElem hm k) :=
      fun k₁ k₂ h ↦ EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w
        (congrArg WreathElem.coordOf h)
    have hS_img : S.image (fun k ↦ w.1 (WreathElem.baseElem hm k)) = psiFinsetLe hle P' := by
      rw [← hw_pin, EquivariantWreathPerm.pin_def]
    have hS_card : S.card = r :=
      calc S.card
          = (S.image (fun k ↦ w.1 (WreathElem.baseElem hm k))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ = (psiFinsetLe hle P').card := congrArg Finset.card hS_img
        _ = r := hP_card_eq
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases peakNeighbors_nonpeak hm w (fun k hk ↦ (Finset.mem_filter.mp hk).2) hS_ne with
      ⟨N, hN_card, hN_np, hN_lt⟩
    have hN_sub : N ⊆ Finset.univ \ S := fun s hs ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, fun hsS ↦ hN_np s hs (Finset.mem_filter.mp hsS).2⟩
    have hcompl_card : (Finset.univ \ S).card = r + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hS_card]
      omega
    have hN_eq : N = Finset.univ \ S :=
      Finset.eq_of_subset_of_card_le hN_sub (by rw [hcompl_card, hN_card, hS_card])
    have hexp_P : ∀ y ∈ psiFinsetLe hle P', m - p ≤ y.expOf.val := fun y hy ↦ by
      rcases mem_psiFinsetLe_iff.mp hy with ⟨z, _, rfl⟩
      rw [WreathElem.expOf_psiEmbLe]; dsimp only; omega
    have hexp_all : ∀ j : Fin (2 * r + 1),
        m - p ≤ (w.1 (WreathElem.baseElem hm j)).expOf.val := fun j ↦ by
      by_cases hjS : j ∈ S
      · exact hexp_P _ (hS_img ▸ Finset.mem_image_of_mem _ hjS)
      · have hjN : j ∈ N := by rw [hN_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
        rcases hN_lt j hjN with ⟨k, hkS, hlt_jk⟩
        have hk_ge := hexp_P _ (hS_img ▸ Finset.mem_image_of_mem _ hkS)
        rcases (WreathElem.lt_iff _ _).mp hlt_jk with hlt_e | ⟨heq_e, _⟩
        · exact hk_ge.trans hlt_e.le
        · exact hk_ge.trans (congrArg Fin.val heq_e).symm.le
    let f : Fin (2 * r + 1) → WreathElem p (2 * r + 1) := fun j ↦
      WreathElem.mk ⟨(w.1 (WreathElem.baseElem hm j)).expOf.val - (m - p),
        by have := (w.1 (WreathElem.baseElem hm j)).expOf.isLt; omega⟩
        (w.1 (WreathElem.baseElem hm j)).coordOf
    have hf : Function.Injective fun j ↦ (f j).coordOf := fun j₁ j₂ h ↦ by
      simp only [f, WreathElem.coordOf_mk hp] at h
      exact EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w h
    let w' := EquivariantWreathPerm.ofBaseFn hp f hf
    have hw_psi : EquivariantWreathPerm.psiPermLe hp hle w' = w := by
      refine wreathPerm_eq_of_eqOn_base hm fun j ↦ ?_
      rw [EquivariantWreathPerm.psiPermLe_apply_baseElem hp hle hm,
        ofBaseFn_apply_baseElem hp f hf j, WreathElem.psiEmbLe_mk]
      have hexp := hexp_all j
      calc WreathElem.mk ⟨(w.1 (WreathElem.baseElem hm j)).expOf.val - (m - p) + (m - p), _⟩
            (w.1 (WreathElem.baseElem hm j)).coordOf
          = WreathElem.mk (w.1 (WreathElem.baseElem hm j)).expOf
              (w.1 (WreathElem.baseElem hm j)).coordOf := by
              congr 1; exact Fin.ext (by dsimp only; omega)
        _ = w.1 (WreathElem.baseElem hm j) := WreathElem.mk_expOf_coordOf hm _
    have hw'_pin : EquivariantWreathPerm.pin hp w' = P' :=
      psiFinsetLe_injective hle <| by
        rw [← EquivariantWreathPerm.pin_psiPermLe hp hle w', hw_psi, hw_pin]
    have hdvd_sub : p ∣ (2 * r + 1) * (m - p) :=
      dvd_mul_of_dvd_right (Nat.dvd_sub hdvd (dvd_refl p)) _
    have hdvd_w' : p ∣ epsilonSum hp w' := by
      have heps := EquivariantWreathPerm.epsilonSum_psiPermLe hp hle w'
      rw [hw_psi] at heps
      exact (Nat.dvd_add_left hdvd_sub).mp (heps ▸ hdvd_w)
    exact mem_apsComplexAllFinset_iff.mpr ⟨hp, w', hdvd_w', hw'_pin⟩
  · intro P hP
    rcases exists_psiFinsetLe_eq_of_mem_sdiff_odd hm hp hdvd r hP with ⟨P', hP', rfl⟩
    exact Finset.mem_image_of_mem _ hP'

/-- Additive `psiFinset` formulation of `\label{thm:odd-reduction}` for `0 < p` and `p ∣ k`. -/
theorem image_psiFinset_sdiff_odd {p k : ℕ} (hp : 0 < p) (hdvd : p ∣ k) (r : ℕ) :
    (apsAllFinset p (2 * r + 1) \ apsComplexAllFinset p p (2 * r + 1)).image
        (psiFinset p (2 * r + 1) k) =
      apsAllFinset (p + k) (2 * r + 1) \ apsComplexAllFinset (p + k) p (2 * r + 1) := by
  have hfun : psiFinset p (2 * r + 1) k = psiFinsetLe (Nat.le_add_right p k) :=
    funext (psiFinset_eq_psiFinsetLe p (2 * r + 1) k)
  rw [hfun]
  exact image_psiFinsetLe_sdiff_odd (Nat.add_pos_left hp k) hp (dvd_add (dvd_refl p) hdvd) r

/-- Monotonicity of `#\APS(m, n)` in `m`: `p ≤ m` implies
`(apsAllFinset p n).card ≤ (apsAllFinset m n).card`. -/
theorem card_apsAllFinset_le_of_le {p m : ℕ} (hle : p ≤ m) (n : ℕ) :
    (apsAllFinset p n).card ≤ (apsAllFinset m n).card := by
  calc (apsAllFinset p n).card
      = ((apsAllFinset p n).image (psiFinsetLe hle)).card :=
        (Finset.card_image_of_injective _ (psiFinsetLe_injective hle)).symm
    _ ≤ (apsAllFinset m n).card := Finset.card_le_card fun _ hQ ↦ by
        rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
        exact psiFinsetLe_mem_apsAllFinset hle hP

/-- Additive cardinal reduction identity (`\label{cor:reduction}`, `Arxiv.tex` line 1048):
for `0 < m`, `0 < p`, and `p ∣ m`,
`#\APS(m, p, 2r + 1) + #\APS(p, 2r + 1) = #\APS(p, p, 2r + 1) + #\APS(m, 2r + 1)`. -/
theorem card_apsComplexAllFinset_odd_add_eq {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) :
    (apsComplexAllFinset m p (2 * r + 1)).card + (apsAllFinset p (2 * r + 1)).card =
      (apsComplexAllFinset p p (2 * r + 1)).card + (apsAllFinset m (2 * r + 1)).card := by
  have hle : p ≤ m := Nat.le_of_dvd hm hdvd
  have himg := congrArg Finset.card (image_psiFinsetLe_sdiff_odd hm hp hdvd r)
  rw [Finset.card_image_of_injective _ (psiFinsetLe_injective hle)] at himg
  have hs₁ := Finset.card_sdiff_add_card_eq_card
    (apsComplexAllFinset_subset_apsAllFinset p p (2 * r + 1))
  have hs₂ := Finset.card_sdiff_add_card_eq_card
    (apsComplexAllFinset_subset_apsAllFinset m p (2 * r + 1))
  omega

/-- Maximal-index `APS_r` cardinal reduction identity (`Arxiv.tex` line 160):
for `0 < m`, `0 < p`, and `p ∣ m`,
`#\APS_r(m, p, 2r + 1) + #\APS_r(p, 2r + 1) = #\APS_r(p, p, 2r + 1) + #\APS_r(m, 2r + 1)`. -/
theorem card_apsComplexFinset_odd_add_eq {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) :
    (apsComplexFinset m p (2 * r + 1) r).card + (apsFinset p (2 * r + 1) r).card =
      (apsComplexFinset p p (2 * r + 1) r).card + (apsFinset m (2 * r + 1) r).card := by
  have hle_r : (2 * r + 1 - 1) / 2 ≤ r := by omega
  rw [apsComplexFinset_eq_apsComplexAllFinset_of_le hle_r, apsFinset_eq_apsAllFinset_of_le hle_r,
    apsComplexFinset_eq_apsComplexAllFinset_of_le hle_r, apsFinset_eq_apsAllFinset_of_le hle_r]
  exact card_apsComplexAllFinset_odd_add_eq hm hp hdvd r

/-- Exact `ℕ` cardinal reduction formula (`\label{cor:reduction}`, `Arxiv.tex` line 1048),
truncation-free by `card_apsAllFinset_le_of_le`. -/
theorem card_apsComplexAllFinset_odd_eq {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) :
    (apsComplexAllFinset m p (2 * r + 1)).card =
      (apsComplexAllFinset p p (2 * r + 1)).card +
        ((apsAllFinset m (2 * r + 1)).card - (apsAllFinset p (2 * r + 1)).card) := by
  have hadd := card_apsComplexAllFinset_odd_add_eq hm hp hdvd r
  have hmono := card_apsAllFinset_le_of_le (Nat.le_of_dvd hm hdvd) (2 * r + 1)
  omega

/-- Integer-cast cardinal reduction formula (`\label{cor:reduction}`, `Arxiv.tex` line 1048). -/
theorem card_apsComplexAllFinset_odd_int_eq {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) :
    ((apsComplexAllFinset m p (2 * r + 1)).card : ℤ) =
      ((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
        (((apsAllFinset m (2 * r + 1)).card : ℤ) - ((apsAllFinset p (2 * r + 1)).card : ℤ)) := by
  have hadd : ((apsComplexAllFinset m p (2 * r + 1)).card : ℤ) +
      ((apsAllFinset p (2 * r + 1)).card : ℤ) =
      ((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
        ((apsAllFinset m (2 * r + 1)).card : ℤ) := by
    exact_mod_cast card_apsComplexAllFinset_odd_add_eq hm hp hdvd r
  linarith

/-- Alternating-sum bridge for `\label{cor:reduction}` (`Arxiv.tex` lines 160, 1041) under
`p ∣ m`: `apsAltSum m (2r + 1) r - apsAltSum p (2r + 1) r` equals both the $(m^i - p^i)$ sum and
the factored $p^i ((m / p)^i - 1)$ sum. -/
theorem apsAltSum_odd_sub_of_dvd {m p : ℕ} (hdvd : p ∣ m) (r : ℕ) :
    apsAltSum (m : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r =
        (∑ i ∈ Finset.range (r + 1),
          ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) * (-1 : ℤ) ^ (i + r)) ∧
      apsAltSum (m : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r =
        ∑ i ∈ Finset.range (r + 1),
          ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * (((m / p : ℕ) : ℤ) ^ i - 1) *
            (-1 : ℤ) ^ (i + r) := by
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
  have hfact : apsAltSum (m : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r =
      ∑ i ∈ Finset.range (r + 1),
        ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * (((m / p : ℕ) : ℤ) ^ i - 1) *
          (-1 : ℤ) ^ (i + r) := by
    nth_rw 1 [← hmul]
    exact apsAltSum_diff_eq p (m / p) r
  refine ⟨hfact.trans (Finset.sum_congr rfl fun i _ ↦ ?_), hfact⟩
  have hm_pow : (p : ℤ) ^ i * ((m / p : ℕ) : ℤ) ^ i = (m : ℤ) ^ i := by
    rw [← mul_pow, ← Nat.cast_mul, hmul]
  calc ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * (((m / p : ℕ) : ℤ) ^ i - 1) * (-1 : ℤ) ^ (i + r)
      = ((2 * r + 1).choose i : ℤ) * ((p : ℤ) ^ i * ((m / p : ℕ) : ℤ) ^ i - (p : ℤ) ^ i) *
          (-1 : ℤ) ^ (i + r) := by ring
    _ = ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) * (-1 : ℤ) ^ (i + r) := by
        rw [hm_pow]

/-- Positive-sum bridge for `\label{cor:reduction}` (`Arxiv.tex` lines 160, 1041): for `0 < m`,
`0 < p`, and `p ∣ m`, `(apsPositiveSum m (2r + 1) r : ℤ) - (apsPositiveSum p (2r + 1) r : ℤ)`
equals the factored alternating binomial sum. -/
theorem apsPositiveSum_odd_sub_of_dvd {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (hdvd : p ∣ m)
    (r : ℕ) :
    (apsPositiveSum m (2 * r + 1) r : ℤ) - (apsPositiveSum p (2 * r + 1) r : ℤ) =
      ∑ i ∈ Finset.range (r + 1),
        ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * (((m / p : ℕ) : ℤ) ^ i - 1) *
          (-1 : ℤ) ^ (i + r) := by
  have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
  have hk : 1 ≤ m / p := Nat.pos_of_mul_pos_left (hmul.symm ▸ hm)
  nth_rw 1 [← hmul]
  exact apsPositiveSum_diff_eq hp hk r

/-- Combined odd-length alternating-sum reduction formula (`\label{cor:reduction}`, Intro line
160): for `0 < m`, `0 < p`, `p ∣ m`, and any `r : ℕ`,
`((apsComplexAllFinset m p (2 * r + 1)).card : ℤ)` equals
`((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
∑ i ∈ Finset.range (r + 1), ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) *
(-1 : ℤ) ^ (i + r)`. -/
theorem card_apsComplexAllFinset_odd_int_eq_altSum {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hdvd : p ∣ m) (r : ℕ) :
    ((apsComplexAllFinset m p (2 * r + 1)).card : ℤ) =
      ((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
        ∑ i ∈ Finset.range (r + 1),
          ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) * (-1 : ℤ) ^ (i + r) := by
  have hdiff : ((apsAllFinset m (2 * r + 1)).card : ℤ) -
      ((apsAllFinset p (2 * r + 1)).card : ℤ) =
      apsAltSum (m : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r := by
    rw [← apsAltSum_floor_eq_card_apsAllFinset hm (Nat.succ_pos (2 * r)),
      ← apsAltSum_floor_eq_card_apsAllFinset hp (Nat.succ_pos (2 * r)),
      show (2 * r + 1 - 1) / 2 = r by omega]
  rw [card_apsComplexAllFinset_odd_int_eq hm hp hdvd r, hdiff, (apsAltSum_odd_sub_of_dvd hdvd r).1]

/-- Multiplicative `m = p * k` odd-length alternating-sum reduction formula
(`\label{cor:reduction}`, `Arxiv.tex` lines 1040–1041): for `0 < p`, `0 < k`, and any `r : ℕ`,
`((apsComplexAllFinset (p * k) p (2 * r + 1)).card : ℤ)` equals
`((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
∑ i ∈ Finset.range (r + 1), ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * ((k : ℤ) ^ i - 1) *
(-1 : ℤ) ^ (i + r)`. -/
theorem card_apsComplexAllFinset_odd_mul_int_eq_altSum {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (r : ℕ) :
    ((apsComplexAllFinset (p * k) p (2 * r + 1)).card : ℤ) =
      ((apsComplexAllFinset p p (2 * r + 1)).card : ℤ) +
        ∑ i ∈ Finset.range (r + 1),
          ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * ((k : ℤ) ^ i - 1) * (-1 : ℤ) ^ (i + r) := by
  have hm : 0 < p * k := Nat.mul_pos hp hk
  have hdiff : ((apsAllFinset (p * k) (2 * r + 1)).card : ℤ) -
      ((apsAllFinset p (2 * r + 1)).card : ℤ) =
      apsAltSum ((p * k : ℕ) : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r := by
    rw [← apsAltSum_floor_eq_card_apsAllFinset hm (Nat.succ_pos (2 * r)),
      ← apsAltSum_floor_eq_card_apsAllFinset hp (Nat.succ_pos (2 * r)),
      show (2 * r + 1 - 1) / 2 = r by omega]
  rw [card_apsComplexAllFinset_odd_int_eq hm hp (dvd_mul_right p k) r, hdiff, apsAltSum_diff_eq]

/-- Maximal-index `APS_r` alternating-sum reduction formula (`Arxiv.tex` line 160): for `0 < m`,
`0 < p`, `p ∣ m`, and any `r : ℕ`,
`((apsComplexFinset m p (2 * r + 1) r).card : ℤ)` equals
`((apsComplexFinset p p (2 * r + 1) r).card : ℤ) +
∑ i ∈ Finset.range (r + 1), ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) *
(-1 : ℤ) ^ (i + r)`. -/
theorem card_apsComplexFinset_odd_int_eq_altSum {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hdvd : p ∣ m) (r : ℕ) :
    ((apsComplexFinset m p (2 * r + 1) r).card : ℤ) =
      ((apsComplexFinset p p (2 * r + 1) r).card : ℤ) +
        ∑ i ∈ Finset.range (r + 1),
          ((2 * r + 1).choose i : ℤ) * ((m : ℤ) ^ i - (p : ℤ) ^ i) * (-1 : ℤ) ^ (i + r) := by
  have hle_r : (2 * r + 1 - 1) / 2 ≤ r := by omega
  rw [apsComplexFinset_eq_apsComplexAllFinset_of_le hle_r,
    apsComplexFinset_eq_apsComplexAllFinset_of_le hle_r]
  exact card_apsComplexAllFinset_odd_int_eq_altSum hm hp hdvd r

end OddComplementBijectionAndReduction

section ConcreteOddReductionWitnesses

/-- Joint non-vacuity and sharpness witness at $r = 1, p = 2, m = 4, n = 3$:
1. $\{\zeta^1(1)\} \in \APS(2, 3) \setminus \APS(2, 2, 3)$ (nonempty source complement);
2. its shift $\Psi_2(\{\zeta^1(1)\}) = \{\xi^3(1)\}$ lies in
   $\APS(4, 3) \setminus \APS(4, 2, 3)$ (nonempty target complement under
   `\label{thm:odd-reduction}`, showing the exponent bound `< m - p` in `\label{lem:APScomplement}`
   is sharp);
3. $\{\xi^0(1)\}$ satisfies `0 < 4 - 2` and lies in $\APS(4, 2, 3)$ by
   `\label{lem:APScomplement}`. -/
theorem odd_reduction_witness_four_two_three :
    ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) ∈
        apsAllFinset 2 3 \ apsComplexAllFinset 2 2 3 ∧
      psiFinsetLe (by decide : 2 ≤ 4)
          ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) =
        ({WreathElem.mk (3 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∧
      ({WreathElem.mk (3 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∈
        apsAllFinset 4 3 \ apsComplexAllFinset 4 2 3 ∧
      ({WreathElem.mk (0 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∈
        apsComplexAllFinset 4 2 3 := by
  have hmem2 := singleton_one_zero_mem_apsAll_sdiff_apsComplex_two_two_three
  have hpsi : psiFinsetLe (by decide : 2 ≤ 4)
      ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) =
      ({WreathElem.mk (3 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) := by
    rw [psiFinsetLe_def, Finset.map_singleton]
    exact congrArg singleton (WreathElem.psiEmbLe_mk (by decide : 2 ≤ 4) 1 0)
  have hmem4 : ({WreathElem.mk (3 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∈
      apsAllFinset 4 3 \ apsComplexAllFinset 4 2 3 := by
    rw [← image_psiFinsetLe_sdiff_odd (m := 4) (p := 2) (by decide) (by decide) (by decide) 1,
      ← hpsi]
    exact Finset.mem_image_of_mem _ hmem2
  have hP0_all : ({WreathElem.mk (0 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∈
      apsAllFinset 4 3 := by
    refine apsFinset_subset_apsAllFinset 4 3 1
      (mem_apsFinset_of_subset_expOf_le (by decide) (i := (0 : Fin 4)) (by decide) (fun z hz ↦ ?_)
        (by rw [Finset.card_singleton]) (by rw [Finset.card_singleton]))
    rw [Finset.mem_singleton] at hz; subst hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact WreathElem.expOf_mk (by decide : 0 < 4) 0 0
  have hP0_c : ({WreathElem.mk (0 : Fin 4) (0 : Fin 3)} : Finset (WreathElem 4 3)) ∈
      apsComplexAllFinset 4 2 3 :=
    mem_apsComplexAllFinset_odd_of_exists_expOf_lt (by decide) (by decide) (by decide) 1 hP0_all
      ⟨WreathElem.mk 0 0, Finset.mem_singleton_self _, by
        rw [WreathElem.expOf_mk (by decide : 0 < 4)]; decide⟩
  exact ⟨hmem2, hpsi, hmem4, hP0_c⟩

/-- Divisibility sharpness counterexample for `\label{thm:odd-reduction}` at
$r = 1, p = 2, m = 3, n = 3$ ($2 \nmid 3$): $\{\zeta^1(1)\} \in \APS(2, 3) \setminus \APS(2, 2, 3)$,
yet its image $\{\xi^2(1)\} = \Psi_1(\{\zeta^1(1)\})$ belongs to $\APS(3, 2, 3)$. -/
theorem odd_reduction_not_dvd_counterexample :
    ¬ (2 ∣ 3) ∧
      ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) ∈
        apsAllFinset 2 3 \ apsComplexAllFinset 2 2 3 ∧
      psiFinsetLe (by decide : 2 ≤ 3)
          ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) ∈
        apsComplexAllFinset 3 2 3 := by
  have hm : 0 < 3 := by decide
  have hpsi : psiFinsetLe (by decide : 2 ≤ 3)
      ({WreathElem.mk (1 : Fin 2) (0 : Fin 3)} : Finset (WreathElem 2 3)) =
      ({WreathElem.mk (2 : Fin 3) (0 : Fin 3)} : Finset (WreathElem 3 3)) := by
    rw [psiFinsetLe_def, Finset.map_singleton]
    exact congrArg singleton (WreathElem.psiEmbLe_mk (by decide : 2 ≤ 3) 1 0)
  let crd3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let f : Fin 3 → WreathElem 3 3 := fun k ↦ WreathElem.mk 2 (crd3 k)
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun _ _ h ↦
    crd3.injective (by simpa only [f, WreathElem.coordOf_mk hm] using h)
  let w := EquivariantWreathPerm.ofBaseFn hm f hf
  have hw_apply : ∀ k : Fin 3, w.1 (WreathElem.baseElem hm k) = f k :=
    fun k ↦ ofBaseFn_apply_baseElem hm f hf k
  have hpeak : ∀ k : Fin 3, EquivariantWreathPerm.IsPeakAt hm w k ↔ k.val = 1 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    fin_cases k <;> simp only [hw_apply, f, WreathElem.mk_lt_mk_iff hm] <;> decide
  have hcrd1 : crd3 1 = 0 := by decide
  have hw_pin : EquivariantWreathPerm.pin hm w = {WreathElem.mk 2 0} := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      have hk1 : k = 1 := Fin.ext ((hpeak k).mp hk); rw [hk1, hw_apply]; simp [f, hcrd1]
    · rintro rfl; exact ⟨1, (hpeak 1).mpr rfl, by rw [hw_apply]; simp [f, hcrd1]⟩
  have heps : epsilonSum hm w = 6 := by
    rw [epsilonSum_ofBaseFn]; simp_rw [f, WreathElem.expOf_mk hm]; decide
  refine ⟨by decide, singleton_one_zero_mem_apsAll_sdiff_apsComplex_two_two_three, ?_⟩
  rw [hpsi]
  exact mem_apsComplexAllFinset_iff.mpr ⟨hm, w, by rw [heps]; decide, hw_pin⟩


end ConcreteOddReductionWitnesses

end Papers.arxiv_2510_03580
