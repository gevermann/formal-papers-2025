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

public import Papers.arxiv_2510_03580.ColoredPinnacles
public import Papers.arxiv_2510_03580.PsiMap

/-!
# Canonical Witness Preservation, Shift Images, and Filtration

Witness and canonical-witness preservation $\psi_k(\omega_P) = \omega_{\Psi_k(P)}$ under shift
embeddings, exact image characterization of $\Psi_k(\APS_d(m, n))$, non-strict and sharp strict
filtrations in $m$, and concrete examples, under standard Lean axioms.

## Main declarations

- `EquivariantWreathPerm.pin_psiPerm`, `psiPerm_canonicalWitness`, `image_apsFinset_psiFinsetLe`,
  `image_apsFinset_psiFinset`.
- `psiFinsetLe_image_apsFinset_subset`, `psiFinset_image_apsFinset_subset`,
  `psiFinsetLe_image_apsFinset_ssubset`, `psiFinset_image_apsFinset_ssubset`.
- `example_wreath_word_three_six`, `example_psi_canonicalWitness_five_five_three`,
  `example_apsFiltrationM_strict_witness`, `not_psiFinsetLe_image_apsFinset_ssubset_zero`,
  `source_erratum_apsFiltrationM_n_le_two`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 181–188, 607–646; `\label{thm: witnessBiject}`, `\label{cor: APSimage}`,
`\label{cor: APSFiltrationM}`).
Non-strict filtration holds for all positive `m, n, k, d` (`psiFinset_image_apsFinset_subset`);
strict containment holds when `1 ≤ d` and `3 ≤ n` (`psiFinset_image_apsFinset_ssubset`), while
collapsing to `{∅}` for `n ≤ 2` (`source_erratum_apsFiltrationM_n_le_two`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section WitnessPreservationAndFiltration

/-- `psiPermLe hm hle w` has a peak at `i : Fin n` iff `w` has a peak at `i`. -/
theorem EquivariantWreathPerm.isPeakAt_psiPermLe_iff {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (w : EquivariantWreathPerm m n) (i : Fin n) :
    EquivariantWreathPerm.IsPeakAt (Nat.lt_of_lt_of_le hm hle)
        (EquivariantWreathPerm.psiPermLe hm hle w) i ↔ EquivariantWreathPerm.IsPeakAt hm w i := by
  have hm' := Nat.lt_of_lt_of_le hm hle
  rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
  simp only [EquivariantWreathPerm.psiPermLe_apply_baseElem hm hle hm' w,
    (WreathElem.psiEmbLe hle).lt_iff_lt]

/-- `psiPerm hm k w` has a peak at `i : Fin n` iff `w` has a peak at `i`. -/
theorem EquivariantWreathPerm.isPeakAt_psiPerm_iff {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (w : EquivariantWreathPerm m n) (i : Fin n) :
    EquivariantWreathPerm.IsPeakAt (Nat.add_pos_left hm k)
        (EquivariantWreathPerm.psiPerm hm k w) i ↔ EquivariantWreathPerm.IsPeakAt hm w i :=
  EquivariantWreathPerm.isPeakAt_psiPermLe_iff hm (Nat.le_add_right m k) w i

/-- Pinnacle set preservation under `psiPermLe`:
`pin _ (psiPermLe hm hle w) = psiFinsetLe hle (pin hm w)`. -/
@[simp, grind =] theorem EquivariantWreathPerm.pin_psiPermLe {m m' n : ℕ} (hm : 0 < m)
    (hle : m ≤ m') (w : EquivariantWreathPerm m n) :
    EquivariantWreathPerm.pin (Nat.lt_of_lt_of_le hm hle)
        (EquivariantWreathPerm.psiPermLe hm hle w) =
      psiFinsetLe hle (EquivariantWreathPerm.pin hm w) := by
  have hm' := Nat.lt_of_lt_of_le hm hle
  ext y; rw [EquivariantWreathPerm.mem_pin_iff, mem_psiFinsetLe_iff]; constructor
  · rintro ⟨i, hi, rfl⟩; rw [EquivariantWreathPerm.psiPermLe_apply_baseElem hm hle hm' w i]
    exact ⟨w.1 (WreathElem.baseElem hm i), (EquivariantWreathPerm.mem_pin_iff hm w _).mpr
      ⟨i, (EquivariantWreathPerm.isPeakAt_psiPermLe_iff hm hle w i).mp hi, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩; rcases (EquivariantWreathPerm.mem_pin_iff hm w z).mp hz with ⟨i, hi, rfl⟩
    exact ⟨i, (EquivariantWreathPerm.isPeakAt_psiPermLe_iff hm hle w i).mpr hi,
      EquivariantWreathPerm.psiPermLe_apply_baseElem hm hle hm' w i⟩

/-- Pinnacle set preservation under `psiPerm`:
`pin _ (psiPerm hm k w) = psiFinset m n k (pin hm w)` (`\label{thm: witnessBiject}`). -/
@[simp, grind =] theorem EquivariantWreathPerm.pin_psiPerm {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (w : EquivariantWreathPerm m n) :
    EquivariantWreathPerm.pin (Nat.add_pos_left hm k) (EquivariantWreathPerm.psiPerm hm k w) =
      psiFinset m n k (EquivariantWreathPerm.pin hm w) :=
  EquivariantWreathPerm.pin_psiPermLe hm (Nat.le_add_right m k) w

/-- `psiFinsetLe hle` sends admissible pinnacle sets in `APS_d(m, n)` into `APS_d(m', n)`. -/
theorem psiFinsetLe_mem_apsFinset {m m' n d : ℕ} (hle : m ≤ m') {P : Finset (WreathElem m n)}
    (hP : P ∈ apsFinset m n d) : psiFinsetLe hle P ∈ apsFinset m' n d := by
  rcases mem_apsFinset_iff.mp hP with ⟨hm, hcard, w, rfl⟩
  exact mem_apsFinset_iff.mpr ⟨Nat.lt_of_lt_of_le hm hle, by simpa using hcard,
    EquivariantWreathPerm.psiPermLe hm hle w, EquivariantWreathPerm.pin_psiPermLe hm hle w⟩

/-- `psiFinset m n k` sends admissible pinnacle sets in `APS_d(m, n)` into `APS_d(m + k, n)`. -/
theorem psiFinset_mem_apsFinset {m n k d : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsFinset m n d) : psiFinset m n k P ∈ apsFinset (m + k) n d :=
  psiFinsetLe_mem_apsFinset (Nat.le_add_right m k) hP

/-- `psiFinsetLe hle` sends `APS(m, n)` into `APS(m', n)`. -/
theorem psiFinsetLe_mem_apsAllFinset {m m' n : ℕ} (hle : m ≤ m') {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) : psiFinsetLe hle P ∈ apsAllFinset m' n := by
  rcases mem_apsAllFinset_iff.mp hP with ⟨hm, w, rfl⟩
  exact mem_apsAllFinset_iff.mpr ⟨Nat.lt_of_lt_of_le hm hle,
    EquivariantWreathPerm.psiPermLe hm hle w, EquivariantWreathPerm.pin_psiPermLe hm hle w⟩

/-- `psiFinset m n k` sends `APS(m, n)` into `APS(m + k, n)` (`\label{thm: witnessBiject}`). -/
theorem psiFinset_mem_apsAllFinset {m n k : ℕ} {P : Finset (WreathElem m n)}
    (hP : P ∈ apsAllFinset m n) : psiFinset m n k P ∈ apsAllFinset (m + k) n :=
  psiFinsetLe_mem_apsAllFinset (Nat.le_add_right m k) hP

/-- Canonical witness preservation under `psiPermLe`:
$\psi_{m'-m}(\omega_P) = \omega_{\Psi_{m'-m}(P)}$. -/
theorem psiPermLe_canonicalWitness {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (P : Finset (WreathElem m n)) (hP : P ∈ apsAllFinset m n) :
    EquivariantWreathPerm.psiPermLe hm hle (canonicalWitness hm P hP) =
      canonicalWitness (Nat.lt_of_lt_of_le hm hle) (psiFinsetLe hle P)
        (psiFinsetLe_mem_apsAllFinset hle hP) := by
  have hm' := Nat.lt_of_lt_of_le hm hle
  refine wreathPerm_eq_of_eqOn_base hm' fun j ↦ ?_
  rw [EquivariantWreathPerm.psiPermLe_apply_baseElem hm hle hm']
  by_cases hp : j.rev.val < 2 * P.card ∧ j.rev.val % 2 = 1
  · have hp' : j.rev.val < 2 * (psiFinsetLe hle P).card ∧ j.rev.val % 2 = 1 := by
      rw [card_psiFinsetLe]; exact hp
    rw [canonicalWitness_apply_baseElem_peak hm P hP hp.1 hp.2,
      canonicalWitness_apply_baseElem_peak hm' _ _ hp'.1 hp'.2,
      show (⟨j.rev.val / 2, by omega⟩ : Fin (psiFinsetLe hle P).card) =
        Fin.cast (card_psiFinsetLe hle P).symm ⟨j.rev.val / 2, by omega⟩ from Fin.ext rfl]
    exact (orderEmbOfFin_psiFinsetLe hle P ⟨j.rev.val / 2, by omega⟩).symm
  · have hnp' : ¬ (j.rev.val < 2 * (psiFinsetLe hle P).card ∧ j.rev.val % 2 = 1) := by
      rw [card_psiFinsetLe]; exact hp
    rw [canonicalWitness_apply_baseElem_nonpeak hm P hP hp,
      canonicalWitness_apply_baseElem_nonpeak hm' _ _ hnp', WreathElem.psiEmbLe_mk]
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · refine valleyCoord_eq_of_wNormSet_eq _ _ (wNormSet_psiFinsetLe hle P).symm _ _ ?_
      dsimp only; simp only [card_psiFinsetLe]

/-- Canonical witness preservation under $\psi_k$: $\psi_k(\omega_P) = \omega_{\Psi_k(P)}$
(`\label{thm: witnessBiject}`). -/
theorem psiPerm_canonicalWitness {m n : ℕ} (hm : 0 < m) (k : ℕ) (P : Finset (WreathElem m n))
    (hP : P ∈ apsAllFinset m n) :
    EquivariantWreathPerm.psiPerm hm k (canonicalWitness hm P hP) =
      canonicalWitness (Nat.add_pos_left hm k) (psiFinset m n k P)
        (psiFinset_mem_apsAllFinset hP) :=
  psiPermLe_canonicalWitness hm (Nat.le_add_right m k) P hP

/-- Exact image characterization of $\Psi_{m'-m}(\APS_d(m, n))$ inside $\APS_d(m', n)$ for
`0 < m` and `m ≤ m'`. -/
theorem image_apsFinset_psiFinsetLe {m m' n d : ℕ} (hm : 0 < m) (hle : m ≤ m') :
    (apsFinset m n d).image (psiFinsetLe hle) =
      (apsFinset m' n d).filter fun Q ↦ ∀ z ∈ Q, m' - m ≤ z.expOf.val := by
  have hm' := Nat.lt_of_lt_of_le hm hle
  ext Q; simp only [Finset.mem_image, Finset.mem_filter]; constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨psiFinsetLe_mem_apsFinset hle hP, fun y hy ↦ ?_⟩
    rcases mem_psiFinsetLe_iff.mp hy with ⟨z, _, rfl⟩
    rw [WreathElem.expOf_psiEmbLe]; dsimp only; omega
  · rintro ⟨hQ, hQexp⟩
    refine ⟨psiPreimageLe hle Q, ?_, psiFinsetLe_psiPreimageLe_eq hle hQexp⟩
    have hQ_all := apsFinset_subset_apsAllFinset m' n d hQ; let ωQ := canonicalWitness hm' Q hQ_all
    have hω_exp : ∀ j : Fin n, m' - m ≤ (ωQ.1 (WreathElem.baseElem hm' j)).expOf.val := fun j ↦ by
      by_cases hp : j.rev.val < 2 * Q.card ∧ j.rev.val % 2 = 1
      · rw [canonicalWitness_apply_baseElem_peak hm' Q hQ_all hp.1 hp.2]
        exact hQexp _ (Finset.orderEmbOfFin_mem Q rfl _)
      · rw [canonicalWitness_nonpeak_expOf hm' Q hQ_all hp]; dsimp only; omega
    let f : Fin n → WreathElem m n := fun j ↦
      WreathElem.mk ⟨(ωQ.1 (WreathElem.baseElem hm' j)).expOf.val - (m' - m),
        by have := (ωQ.1 (WreathElem.baseElem hm' j)).expOf.isLt; omega⟩
        (ωQ.1 (WreathElem.baseElem hm' j)).coordOf
    have hf : Function.Injective fun j ↦ (f j).coordOf := fun j₁ j₂ h ↦ by
      simp only [f, WreathElem.coordOf_mk hm] at h
      exact EquivariantWreathPerm.injective_coordOf_apply_baseElem hm' ωQ h
    let w := EquivariantWreathPerm.ofBaseFn hm f hf
    have hw_psi : EquivariantWreathPerm.psiPermLe hm hle w = ωQ := by
      refine wreathPerm_eq_of_eqOn_base hm' fun j ↦ ?_
      have hwj : w.1 (WreathElem.baseElem hm j) = f j := ofBaseFn_apply_baseElem hm f hf j
      rw [EquivariantWreathPerm.psiPermLe_apply_baseElem hm hle hm', hwj, WreathElem.psiEmbLe_mk]
      have hexp := hω_exp j
      calc WreathElem.mk ⟨(ωQ.1 (WreathElem.baseElem hm' j)).expOf.val - (m' - m) + (m' - m), _⟩
            (ωQ.1 (WreathElem.baseElem hm' j)).coordOf
          = WreathElem.mk (ωQ.1 (WreathElem.baseElem hm' j)).expOf
              (ωQ.1 (WreathElem.baseElem hm' j)).coordOf := by
              congr 1; exact Fin.ext (by dsimp only; omega)
        _ = ωQ.1 (WreathElem.baseElem hm' j) := WreathElem.mk_expOf_coordOf hm' _
    have hP_eq : EquivariantWreathPerm.pin hm w = psiPreimageLe hle Q :=
      psiFinsetLe_injective hle <| by
        rw [← EquivariantWreathPerm.pin_psiPermLe hm hle w, hw_psi,
          pin_canonicalWitness hm' Q hQ_all, psiFinsetLe_psiPreimageLe_eq hle hQexp]
    have hcard_le : (psiPreimageLe hle Q).card ≤ d := by
      have hQc := (mem_apsFinset_iff.mp hQ).2.1
      rwa [← psiFinsetLe_psiPreimageLe_eq hle hQexp, card_psiFinsetLe] at hQc
    exact mem_apsFinset_iff.mpr ⟨hm, hcard_le, w, hP_eq⟩

/-- Exact image characterization `\label{cor: APSimage}` (`Arxiv.tex` lines 628–636):
$\Psi_k(\APS_d(m, n)) = \{Q \in \APS_d(m + k, n) \mid \forall z \in Q,\; k \le \mathrm{expOf}(z)\}$
for `0 < m`. -/
theorem image_apsFinset_psiFinset {m n d : ℕ} (hm : 0 < m) (k : ℕ) :
    (apsFinset m n d).image (psiFinset m n k) =
      (apsFinset (m + k) n d).filter fun Q ↦ ∀ z ∈ Q, k ≤ z.expOf.val := by
  have hfun : psiFinset m n k = psiFinsetLe (Nat.le_add_right m k) := rfl
  rw [hfun]; simpa only [Nat.add_sub_cancel_left] using
    image_apsFinset_psiFinsetLe (d := d) (n := n) hm (Nat.le_add_right m k)

/-- Disjoint-complement formulation of `\label{cor: APSimage}`:
$\Psi_k(\APS_d(m, n)) = \APS_d(m + k, n) \cap \mathcal{P}(I_n^{m+k} \setminus \{z \mid
\mathrm{expOf}(z) < k\})$. -/
theorem image_apsFinset_psiFinset_disjoint {m n d : ℕ} (hm : 0 < m) (k : ℕ) :
    (apsFinset m n d).image (psiFinset m n k) =
      (apsFinset (m + k) n d).filter fun Q ↦
        Disjoint Q (Finset.univ.filter fun z : WreathElem (m + k) n ↦ z.expOf.val < k) := by
  rw [image_apsFinset_psiFinset hm k]; congr 1; ext Q
  simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

/-- Filtration step (`\label{cor: APSFiltrationM}`) in `psiFinsetLe` form: for `0 < m₁` and
`m₁ ≤ m₂ ≤ M`, $\Psi_{M-m_1}(\APS_d(m_1, n)) \subseteq \Psi_{M-m_2}(\APS_d(m_2, n))$. -/
theorem psiFinsetLe_image_apsFinset_subset {m₁ m₂ M n d : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (h₂M : m₂ ≤ M) :
    (apsFinset m₁ n d).image (psiFinsetLe (h₁₂.trans h₂M)) ⊆
      (apsFinset m₂ n d).image (psiFinsetLe h₂M) := by
  have hm₂ := Nat.lt_of_lt_of_le hm₁ h₁₂
  rw [image_apsFinset_psiFinsetLe hm₁ (h₁₂.trans h₂M), image_apsFinset_psiFinsetLe hm₂ h₂M]
  intro Q hQ; rcases Finset.mem_filter.mp hQ with ⟨hQaps, hQexp⟩
  exact Finset.mem_filter.mpr ⟨hQaps, fun z hz ↦ le_trans (by omega) (hQexp z hz)⟩

/-- Filtration inclusion `\label{cor: APSFiltrationM}` (`Arxiv.tex` lines 641–646) in the
additive parameterization `m₁ + k₁ = m₂ + k₂` with `m₁ ≤ m₂`. -/
theorem psiFinset_image_apsFinset_subset_of_add_eq {m₁ m₂ k₁ k₂ n d : ℕ} (hm₁ : 0 < m₁)
    (h₁₂ : m₁ ≤ m₂) (hadd : m₁ + k₁ = m₂ + k₂) :
    ((apsFinset m₁ n d).image (psiFinset m₁ n k₁)).image (psiFinsetLe hadd.le) ⊆
      (apsFinset m₂ n d).image (psiFinset m₂ n k₂) := by
  intro Q hQ; rcases Finset.mem_image.mp hQ with ⟨R, hR, rfl⟩
  rcases Finset.mem_image.mp hR with ⟨P, hP, rfl⟩
  have hsub := psiFinsetLe_image_apsFinset_subset (d := d) (n := n) hm₁ h₁₂ (Nat.le_add_right m₂ k₂)
  rw [show psiFinsetLe hadd.le (psiFinset m₁ n k₁ P) =
      psiFinsetLe (h₁₂.trans (Nat.le_add_right m₂ k₂)) P by
    rw [psiFinset_eq_psiFinsetLe, psiFinsetLe_trans]]
  exact hsub (Finset.mem_image.mpr ⟨P, hP, rfl⟩)

/-- Stepwise filtration inclusion `\label{cor: APSFiltrationM}`:
$\Psi_{k+1}(\APS_d(m, n)) \subseteq \Psi_k(\APS_d(m + 1, n))$ (transported via
`m + (k + 1) ≤ (m + 1) + k`). -/
theorem psiFinset_image_apsFinset_subset {m n d : ℕ} (hm : 0 < m) (k : ℕ) :
    ((apsFinset m n d).image (psiFinset m n (k + 1))).image
        (psiFinsetLe (by omega : m + (k + 1) ≤ (m + 1) + k)) ⊆
      (apsFinset (m + 1) n d).image (psiFinset (m + 1) n k) :=
  psiFinset_image_apsFinset_subset_of_add_eq hm (Nat.le_succ m) (by omega)

/-- Sharp strict filtration (`\label{cor: APSFiltrationM}`, `Arxiv.tex` lines 641–646) in
`psiFinsetLe` form: for `0 < m₁`, `m₁ < m₂ ≤ M`, `1 ≤ d`, and `3 ≤ n`, the inclusion
$\Psi_{M-m_1}(\APS_d(m_1, n)) \subsetneq \Psi_{M-m_2}(\APS_d(m_2, n))$ is strict, witnessed
by the singleton $\{\zeta_M^{M - m_2}(1)\}$. -/
theorem psiFinsetLe_image_apsFinset_ssubset {m₁ m₂ M n d : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ < m₂)
    (h₂M : m₂ ≤ M) (hd : 1 ≤ d) (hn : 3 ≤ n) :
    (apsFinset m₁ n d).image (psiFinsetLe (h₁₂.le.trans h₂M)) ⊂
      (apsFinset m₂ n d).image (psiFinsetLe h₂M) := by
  rw [Finset.ssubset_iff_of_subset (psiFinsetLe_image_apsFinset_subset hm₁ h₁₂.le h₂M)]
  have hm₂ : 0 < m₂ := lt_trans hm₁ h₁₂
  have hM : 0 < M := lt_of_lt_of_le hm₂ h₂M
  have hexp_lt : M - m₂ < M - 1 := by omega
  let i : Fin M := ⟨M - m₂, by omega⟩
  let Q : Finset (WreathElem M n) := {WreathElem.mk i ⟨0, by omega⟩}
  have hsub : Q ⊆ Finset.univ.filter fun z : WreathElem M n ↦ z.expOf = i := fun z hz ↦ by
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, WreathElem.expOf_mk hM _ _⟩
  have hQ_aps : Q ∈ apsFinset M n d :=
    mem_apsFinset_of_subset_expOf_le hM hexp_lt hsub (by rw [Finset.card_singleton]; omega)
      (by rw [Finset.card_singleton]; exact hd)
  refine ⟨Q, ?_, ?_⟩
  · rw [image_apsFinset_psiFinsetLe hm₂ h₂M, Finset.mem_filter]
    refine ⟨hQ_aps, fun z hz ↦ ?_⟩
    rw [Finset.mem_singleton.mp hz, WreathElem.expOf_mk hM]
  · rw [image_apsFinset_psiFinsetLe hm₁ (h₁₂.le.trans h₂M), Finset.mem_filter]
    intro ⟨_, hQexp⟩
    have hle := hQexp (WreathElem.mk i ⟨0, by omega⟩) (Finset.mem_singleton_self _)
    rw [WreathElem.expOf_mk hM] at hle
    dsimp only [i] at hle
    omega

/-- Sharp strict filtration (`\label{cor: APSFiltrationM}`) in the additive parameterization
`m₁ + k₁ = m₂ + k₂` with `0 < m₁ < m₂`, `1 ≤ d`, and `3 ≤ n`. -/
theorem psiFinset_image_apsFinset_ssubset_of_add_eq {m₁ m₂ k₁ k₂ n d : ℕ} (hm₁ : 0 < m₁)
    (h₁₂ : m₁ < m₂) (hadd : m₁ + k₁ = m₂ + k₂) (hd : 1 ≤ d) (hn : 3 ≤ n) :
    ((apsFinset m₁ n d).image (psiFinset m₁ n k₁)).image (psiFinsetLe hadd.le) ⊂
      (apsFinset m₂ n d).image (psiFinset m₂ n k₂) := by
  have hss := psiFinsetLe_image_apsFinset_ssubset (n := n) (d := d) hm₁ h₁₂
    (Nat.le_add_right m₂ k₂) hd hn
  have heq : ((apsFinset m₁ n d).image (psiFinset m₁ n k₁)).image (psiFinsetLe hadd.le) =
      (apsFinset m₁ n d).image (psiFinsetLe (h₁₂.le.trans (Nat.le_add_right m₂ k₂))) := by
    ext Q; simp only [Finset.mem_image]
    constructor
    · rintro ⟨R, ⟨P, hP, rfl⟩, rfl⟩
      exact ⟨P, hP, by rw [psiFinset_eq_psiFinsetLe, psiFinsetLe_trans]⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨psiFinset m₁ n k₁ P, ⟨P, hP, rfl⟩, by rw [psiFinset_eq_psiFinsetLe, psiFinsetLe_trans]⟩
  rw [heq]; exact hss

/-- Sharp stepwise strict filtration (`\label{cor: APSFiltrationM}`): for `0 < m`, `k : ℕ`,
`1 ≤ d`, and `3 ≤ n`, $\Psi_{k+1}(\APS_d(m, n)) \subsetneq \Psi_k(\APS_d(m + 1, n))$. -/
theorem psiFinset_image_apsFinset_ssubset {m n d : ℕ} (hm : 0 < m) (k : ℕ) (hd : 1 ≤ d)
    (hn : 3 ≤ n) :
    ((apsFinset m n d).image (psiFinset m n (k + 1))).image
        (psiFinsetLe (by omega : m + (k + 1) ≤ (m + 1) + k)) ⊂
      (apsFinset (m + 1) n d).image (psiFinset (m + 1) n k) :=
  psiFinset_image_apsFinset_ssubset_of_add_eq hm (Nat.lt_succ_self m) (by omega) hd hn

end WitnessPreservationAndFiltration

section WitnessAndFiltrationExamples

/-- Characterization of `IsPeakAt` for a permutation constructed via
`EquivariantWreathPerm.ofBaseFn` from explicit exponent and coordinate functions. -/
theorem EquivariantWreathPerm.isPeakAt_ofBaseFn_mk_iff {m n : ℕ} (hm : 0 < m)
    (exp : Fin n → Fin m) (crd : Fin n → Fin n)
    (hf : Function.Injective fun j ↦ (WreathElem.mk (exp j) (crd j)).coordOf) (k : Fin n) :
    EquivariantWreathPerm.IsPeakAt hm
        (EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf) k ↔
      0 < k.val ∧ ∃ h : k.val + 1 < n,
        (exp k < exp ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ ∨
          (exp ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ = exp k ∧
            crd k < crd ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)) ∧
        (exp k < exp ⟨k.val + 1, h⟩ ∨
          (exp ⟨k.val + 1, h⟩ = exp k ∧ crd k < crd ⟨k.val + 1, h⟩)) := by
  rw [EquivariantWreathPerm.isPeakAt_iff]
  have hw : ∀ j, (EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf).1
      (WreathElem.baseElem hm j) = WreathElem.mk (exp j) (crd j) :=
    fun j ↦ ofBaseFn_apply_baseElem hm _ hf j
  simp only [hw, WreathElem.mk_lt_mk_iff hm]

/-- Pinnacle set of a permutation constructed via `EquivariantWreathPerm.ofBaseFn` whose peaks are
precisely `k₁` and `k₂`. -/
theorem EquivariantWreathPerm.pin_ofBaseFn_pair {m n : ℕ} (hm : 0 < m) (exp : Fin n → Fin m)
    (crd : Fin n → Fin n)
    (hf : Function.Injective fun j ↦ (WreathElem.mk (exp j) (crd j)).coordOf)
    (k₁ k₂ : Fin n)
    (hpeak : ∀ k : Fin n, EquivariantWreathPerm.IsPeakAt hm
      (EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf) k ↔
        k = k₁ ∨ k = k₂) :
    EquivariantWreathPerm.pin hm
      (EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf) =
      {WreathElem.mk (exp k₁) (crd k₁), WreathElem.mk (exp k₂) (crd k₂)} := by
  ext z; rw [EquivariantWreathPerm.mem_pin_iff]; constructor
  · rintro ⟨k, hk, rfl⟩; rcases (hpeak k).mp hk with rfl | rfl <;>
      simp [ofBaseFn_apply_baseElem]
  · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨k₁, (hpeak k₁).mpr (Or.inl rfl), ofBaseFn_apply_baseElem hm _ hf k₁⟩
    · exact ⟨k₂, (hpeak k₂).mpr (Or.inr rfl), ofBaseFn_apply_baseElem hm _ hf k₂⟩

/-- Unlabelled source example (`Arxiv.tex` lines 181–188): for `m = 3, n = 6`, the word
$\xi^2(6)\xi(1)\xi(3)\xi^2(4)\xi^0(2)\xi^2(5)$ defines an element $w \in \Z_3 \wr S_6$ with
the prescribed images on `[6]` and pinnacle set $\{\xi(1), \xi^0(2)\}$. -/
theorem example_wreath_word_three_six :
    let hm : 0 < 3 := by decide
    ∃ w : EquivariantWreathPerm 3 6,
      w.1 (WreathElem.baseElem hm 5) = WreathElem.mk 2 5 ∧
      w.1 (WreathElem.baseElem hm 4) = WreathElem.mk 1 0 ∧
      w.1 (WreathElem.baseElem hm 3) = WreathElem.mk 1 2 ∧
      w.1 (WreathElem.baseElem hm 2) = WreathElem.mk 2 3 ∧
      w.1 (WreathElem.baseElem hm 1) = WreathElem.mk 0 1 ∧
      w.1 (WreathElem.baseElem hm 0) = WreathElem.mk 2 4 ∧
      EquivariantWreathPerm.pin hm w = {WreathElem.mk 1 0, WreathElem.mk 0 1} := by
  have hm : 0 < 3 := by decide
  let exp : Fin 6 → Fin 3 := fun k ↦ match k.val with
    | 5 => 2 | 4 => 1 | 3 => 1 | 2 => 2 | 1 => 0 | _ => 2
  let crd : Fin 6 → Fin 6 := fun k ↦ match k.val with
    | 5 => 5 | 4 => 0 | 3 => 2 | 2 => 3 | 1 => 1 | _ => 4
  let inv : Fin 6 → Fin 6 := fun c ↦ match c.val with
    | 5 => 5 | 0 => 4 | 2 => 3 | 3 => 2 | 1 => 1 | _ => 0
  have hf : Function.Injective fun j ↦ (WreathElem.mk (exp j) (crd j)).coordOf := fun k₁ k₂ h ↦ by
    simp only [WreathElem.coordOf_mk hm] at h
    have hi : ∀ k : Fin 6, inv (crd k) = k := by decide
    rw [← hi k₁, ← hi k₂, h]
  let w := EquivariantWreathPerm.ofBaseFn hm (fun j ↦ WreathElem.mk (exp j) (crd j)) hf
  have hw_app : ∀ k : Fin 6, w.1 (WreathElem.baseElem hm k) = WreathElem.mk (exp k) (crd k) :=
    fun k ↦ ofBaseFn_apply_baseElem hm _ _ k
  refine ⟨w, hw_app 5, hw_app 4, hw_app 3, hw_app 2, hw_app 1, hw_app 0, ?_⟩
  exact EquivariantWreathPerm.pin_ofBaseFn_pair hm exp crd hf 4 1 fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_ofBaseFn_mk_iff hm exp crd hf]; fin_cases k <;> decide

private lemma example_five_five_order_valleys
    (P : Finset (WreathElem 5 5)) (hP_eq : P = {WreathElem.mk 4 2, WreathElem.mk 3 1})
    (hP_card : P.card = 2) (hnorm_card : (wNormSet P).card = P.card) :
    (P.orderEmbOfFin rfl ⟨0, by rw [hP_card]; decide⟩ = WreathElem.mk 4 2 ∧
      P.orderEmbOfFin rfl ⟨1, by rw [hP_card]; decide⟩ = WreathElem.mk 3 1) ∧
    (valleyCoord P hnorm_card ⟨0, by rw [hP_card]; decide⟩ = 4 ∧
      valleyCoord P hnorm_card ⟨1, by rw [hP_card]; decide⟩ = 3 ∧
      valleyCoord P hnorm_card ⟨2, by rw [hP_card]; decide⟩ = 0) := by
  subst hP_eq
  have hm : 0 < 5 := by decide
  constructor
  · have hlt01 := (Finset.orderEmbOfFin {WreathElem.mk (4 : Fin 5) (2 : Fin 5), WreathElem.mk 3 1}
        rfl).strictMono (show (⟨0, by rw [hP_card]; decide⟩ : Fin _) < ⟨1, by rw [hP_card]; decide⟩
        from Fin.mk_lt_mk.mpr (by decide))
    have hm0 := Finset.orderEmbOfFin_mem
      ({WreathElem.mk (4 : Fin 5) (2 : Fin 5), WreathElem.mk 3 1}) rfl ⟨0, by rw [hP_card]; decide⟩
    have hm1 := Finset.orderEmbOfFin_mem
      ({WreathElem.mk (4 : Fin 5) (2 : Fin 5), WreathElem.mk 3 1}) rfl ⟨1, by rw [hP_card]; decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    have h42 : WreathElem.mk (4 : Fin 5) (2 : Fin 5) < WreathElem.mk 3 1 := by
      rw [WreathElem.mk_lt_mk_iff hm]; decide
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
      try (rw [h0, h1] at hlt01; exact absurd hlt01 (lt_irrefl _))
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at hlt01; exact absurd (lt_trans h42 hlt01) (lt_irrefl _)
  · have hmem : ∀ j : Fin (5 - _), (valleyCoord _ hnorm_card j).val = 0 ∨
        (valleyCoord _ hnorm_card j).val = 3 ∨ (valleyCoord _ hnorm_card j).val = 4 := fun j ↦ by
      have hn := valleyCoord_notMem_wNormSet _ hnorm_card j
      simp only [mem_wNormSet_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, WreathElem.coordOf_mk hm, not_or] at hn
      have hlt5 := (valleyCoord _ hnorm_card j).isLt
      have h1 : (valleyCoord _ hnorm_card j).val ≠ 1 := fun h ↦ hn.2 (Fin.ext h.symm)
      have h2 : (valleyCoord _ hnorm_card j).val ≠ 2 := fun h ↦ hn.1 (Fin.ext h.symm)
      omega
    have h01 := Fin.lt_def.mp <| valleyCoord_strictAnti _ hnorm_card (show
      (⟨0, by rw [hP_card]; decide⟩ : Fin _) < ⟨1, by rw [hP_card]; decide⟩ from
        Fin.mk_lt_mk.mpr (by decide))
    have h12 := Fin.lt_def.mp <| valleyCoord_strictAnti _ hnorm_card (show
      (⟨1, by rw [hP_card]; decide⟩ : Fin _) < ⟨2, by rw [hP_card]; decide⟩ from
        Fin.mk_lt_mk.mpr (by decide))
    simp only [Fin.ext_iff]
    rcases hmem ⟨0, by rw [hP_card]; decide⟩ with h0 | h0 | h0 <;>
      rcases hmem ⟨1, by rw [hP_card]; decide⟩ with h1 | h1 | h1 <;>
      rcases hmem ⟨2, by rw [hP_card]; decide⟩ with h2 | h2 | h2 <;> omega

/-- Source example (`Arxiv.tex` lines 618–625): for `m = 5, n = 5, k = 3` and
$P = \{\xi^4(3), \xi^3(2)\} \in \APS(5, 5)$, $\omega_P$ matches
$\xi^4(5)\xi^4(3)\xi^4(4)\xi^3(2)\xi^4(1)$ and $\psi_3(\omega_P) = \omega_{\Psi_3(P)}$ matches
$\zeta^7(5)\zeta^7(3)\zeta^7(4)\zeta^6(2)\zeta^7(1)$. -/
theorem example_psi_canonicalWitness_five_five_three :
    let hm : 0 < 5 := by decide
    let P : Finset (WreathElem 5 5) := {WreathElem.mk 4 2, WreathElem.mk 3 1}
    ∃ hP : P ∈ apsAllFinset 5 5,
      EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP) =
        canonicalWitness (by decide : 0 < 5 + 3) (psiFinset 5 5 3 P)
          (psiFinset_mem_apsAllFinset hP) ∧
      (EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP)).1
          (WreathElem.baseElem (by decide : 0 < 5 + 3) 4) = WreathElem.mk 7 4 ∧
      (EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP)).1
          (WreathElem.baseElem (by decide : 0 < 5 + 3) 3) = WreathElem.mk 7 2 ∧
      (EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP)).1
          (WreathElem.baseElem (by decide : 0 < 5 + 3) 2) = WreathElem.mk 7 3 ∧
      (EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP)).1
          (WreathElem.baseElem (by decide : 0 < 5 + 3) 1) = WreathElem.mk 6 1 ∧
      (EquivariantWreathPerm.psiPerm hm 3 (canonicalWitness hm P hP)).1
          (WreathElem.baseElem (by decide : 0 < 5 + 3) 0) = WreathElem.mk 7 0 := by
  have hm : 0 < 5 := by decide
  let P : Finset (WreathElem 5 5) := {WreathElem.mk 4 2, WreathElem.mk 3 1}
  let exp : Fin 5 → Fin 5 := fun k ↦ if k.val = 1 then 3 else 4
  let crd : Fin 5 → Fin 5 := fun k ↦ match k.val with
    | 4 => 4 | 3 => 2 | 2 => 3 | 1 => 1 | _ => 0
  let inv : Fin 5 → Fin 5 := fun c ↦ match c.val with
    | 4 => 4 | 2 => 3 | 3 => 2 | 1 => 1 | _ => 0
  have hf : Function.Injective fun j ↦ (WreathElem.mk (exp j) (crd j)).coordOf := fun k₁ k₂ h ↦ by
    simp only [WreathElem.coordOf_mk hm] at h
    have hi : ∀ k : Fin 5, inv (crd k) = k := by decide
    rw [← hi k₁, ← hi k₂, h]
  have hw_pin := EquivariantWreathPerm.pin_ofBaseFn_pair hm exp crd hf 3 1 fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_ofBaseFn_mk_iff hm exp crd hf]; fin_cases k <;> decide
  have hP : P ∈ apsAllFinset 5 5 := mem_apsAllFinset_iff.mpr ⟨hm, _, hw_pin⟩
  have hP_card : P.card = 2 := Finset.card_pair (by rw [ne_eq, WreathElem.mk_eq_mk_iff]; decide)
  have hnorm_card : (wNormSet P).card = P.card := card_wNormSet_of_mem_apsAllFinset hP
  rcases example_five_five_order_valleys P rfl hP_card hnorm_card with ⟨hord0, hvals⟩
  refine ⟨hP, psiPerm_canonicalWitness hm 3 P hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EquivariantWreathPerm.psiPerm_apply_baseElem, canonicalWitness_apply_baseElem_nonpeak_even
      hm P hP (by rw [hP_card]; decide) (by decide), show (⟨(4 : Fin 5).rev.val / 2, _⟩ :
      Fin (5 - P.card)) = ⟨0, by rw [hP_card]; decide⟩ from Fin.ext rfl, hvals.1,
      WreathElem.psiEmb_mk]; rfl
  · rw [EquivariantWreathPerm.psiPerm_apply_baseElem, canonicalWitness_apply_baseElem_peak hm P hP
      (by rw [hP_card]; decide) (by decide), show (⟨(3 : Fin 5).rev.val / 2, _⟩ : Fin P.card) =
      ⟨0, by rw [hP_card]; decide⟩ from Fin.ext rfl, hord0.1, WreathElem.psiEmb_mk]; rfl
  · rw [EquivariantWreathPerm.psiPerm_apply_baseElem, canonicalWitness_apply_baseElem_nonpeak_even
      hm P hP (by rw [hP_card]; decide) (by decide), show (⟨(2 : Fin 5).rev.val / 2, _⟩ :
      Fin (5 - P.card)) = ⟨1, by rw [hP_card]; decide⟩ from Fin.ext rfl, hvals.2.1,
      WreathElem.psiEmb_mk]; rfl
  · rw [EquivariantWreathPerm.psiPerm_apply_baseElem, canonicalWitness_apply_baseElem_peak hm P hP
      (by rw [hP_card]; decide) (by decide), show (⟨(1 : Fin 5).rev.val / 2, _⟩ : Fin P.card) =
      ⟨1, by rw [hP_card]; decide⟩ from Fin.ext rfl, hord0.2, WreathElem.psiEmb_mk]; rfl
  · rw [EquivariantWreathPerm.psiPerm_apply_baseElem, canonicalWitness_apply_baseElem_nonpeak_tail
      hm P hP (by rw [hP_card]; decide), show (⟨(0 : Fin 5).rev.val - P.card, _⟩ :
      Fin (5 - P.card)) = ⟨2, by rw [hP_card]; decide⟩ from Fin.ext (by simp [hP_card]),
      hvals.2.2, WreathElem.psiEmb_mk]; rfl

/-- Negative sharpness witness for `\label{cor: APSFiltrationM}`: `{ξ^0(2)} ∈ APS_1(2, 3)` does
not lie in `Ψ_1(APS_1(1, 3))`, proving strictness $\Psi_1(\APS_1(1, 3)) \subsetneq \APS_1(2, 3)$. -/
theorem example_apsFiltrationM_strict_witness :
    let P : Finset (WreathElem 2 3) := {WreathElem.mk 0 1}
    P ∈ apsFinset 2 3 1 ∧ P ∉ (apsFinset 1 3 1).image (psiFinset 1 3 1) := by
  have hm : 0 < 2 := by decide
  let P : Finset (WreathElem 2 3) := {WreathElem.mk 0 1}
  have hsub : P ⊆ Finset.univ.filter fun z : WreathElem 2 3 ↦ z.expOf = 0 := fun z hz ↦ by
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, WreathElem.expOf_mk hm _ _⟩
  refine ⟨mem_apsFinset_of_subset_expOf_le hm (by decide : (0 : Fin 2).val < 2 - 1) hsub
      (by rw [Finset.card_singleton]) (by rw [Finset.card_singleton]), fun himg ↦ ?_⟩
  rw [image_apsFinset_psiFinset Nat.one_pos 1, Finset.mem_filter] at himg
  have hle := himg.2 (WreathElem.mk 0 1) (Finset.mem_singleton_self _)
  rw [WreathElem.expOf_mk hm] at hle; revert hle; decide

private lemma apsFinset_eq_singleton_empty_of_zero {m n d : ℕ} (hm : 0 < m)
    (hzero : d = 0 ∨ n ≤ 2) : apsFinset m n d = {∅} := by
  ext P; rw [Finset.mem_singleton]; constructor
  · intro hP
    rcases mem_apsFinset_iff.mp hP with ⟨hm', hcard_d, w, rfl⟩
    have hcard_n := EquivariantWreathPerm.card_pin_le hm' w
    have h0 : (EquivariantWreathPerm.pin hm' w).card = 0 := by rcases hzero with rfl | hn <;> omega
    exact Finset.card_eq_zero.mp h0
  · rintro rfl; exact apsFinset_mono (Nat.zero_le d) (empty_mem_apsFinset hm)

/-- Boundary sharpness of `1 ≤ d` in `psiFinsetLe_image_apsFinset_ssubset`: at `d = 0`, both sides
equal `{∅}`, so strict containment does not hold. -/
theorem not_psiFinsetLe_image_apsFinset_ssubset_zero {m₁ m₂ M n : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (h₂M : m₂ ≤ M) :
    ¬ ((apsFinset m₁ n 0).image (psiFinsetLe (h₁₂.trans h₂M)) ⊂
      (apsFinset m₂ n 0).image (psiFinsetLe h₂M)) := by
  have hm₂ := lt_of_lt_of_le hm₁ h₁₂
  rw [apsFinset_eq_singleton_empty_of_zero hm₁ (Or.inl rfl),
    apsFinset_eq_singleton_empty_of_zero hm₂ (Or.inl rfl)]
  simp [psiFinsetLe_empty]

/-- Counterexample to strictness in `\label{cor: APSFiltrationM}` (`Arxiv.tex` lines 641–646)
when `n ≤ 2` (including positive `m = 2, n = 2, d = 1`): every admissible pinnacle set has
cardinality `≤ ⌊(n - 1) / 2⌋ = 0`, so strict containment fails. -/
theorem source_erratum_apsFiltrationM_n_le_two {m₁ m₂ M n d : ℕ} (hm₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂)
    (h₂M : m₂ ≤ M) (hn : n ≤ 2) :
    ¬ ((apsFinset m₁ n d).image (psiFinsetLe (h₁₂.trans h₂M)) ⊂
      (apsFinset m₂ n d).image (psiFinsetLe h₂M)) := by
  have hm₂ := lt_of_lt_of_le hm₁ h₁₂
  rw [apsFinset_eq_singleton_empty_of_zero hm₁ (Or.inr hn),
    apsFinset_eq_singleton_empty_of_zero hm₂ (Or.inr hn)]
  simp [psiFinsetLe_empty]

end WitnessAndFiltrationExamples

end Papers.arxiv_2510_03580
