module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.GaussianBijections
public import Papers.arxiv_2510_22308.Hypermaps

/-!
# Bipartite Non-Crossing Annular Pairings and Laguerre Ribbon Graph Bijections

Formalization of Section 3.1 ("Laguerre Ensemble Moments in Terms of Bipartite Ribbon Graphs and
Pairings") of Rahman, Munoz George, and Mingo (`arXiv:2510.22308`, 2025-10-25): the bipartite
non-crossing annular pairing sets `\widetilde{\NC}_2^{\delta,p}(2n, -2n)`,
`\widetilde{\NC}_2^{{\rm T},p}(2n)`, and `\widetilde{\NC}_2^{{\rm K},p}(2n)` (Definition 12), the
bijections and equality `\widetilde{a}_{1,p}(n) = \widetilde{\NC}_2^{{\rm T},p}(2n)`,
`\widetilde{b}_{1,p}(n) \simeq \widetilde{\NC}_2^{\delta,p}(2n, -2n)`, and
`\widetilde{b}_{2,p}(n) \simeq \widetilde{\NC}_2^{{\rm K},p}(2n)` (Proposition 8 and Remark), the
upper-bound erratum on `\widetilde{\NC}_2^{{\rm K},p}(2n)` at `n = 3, p = 1`, and the concrete
`n = 3` (`2n = 6`) bipartite pairing witnesses from Figure 11.

Note on parametrization: Definition 12 states its sets at an even size `m = 2 * n` (`n = m / 2`),
whereas Proposition 8 evaluates Definition 12 at `2 * n`. Matching `Hypermaps.lean`, our
declarations are parametrized directly by `p n : ℕ` on `Fin (2 * n)` and `Fin (2 * n) × Bool`.
Membership in each set automatically forces `0 < n` and `1 ≤ p ∧ p ≤ n`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `isPosBlack_inv_mul_tildeOne_iff_of_white`,
  `orbitCount_inv_mul_tildeOne_subtype_isPosBlack`: bipartition-preservation and black/white
  boundary orbit-count bridge lemmas.
- `ncBipartiteSymAnnular`, `ncBipartiteTorusPairingSlice`, `ncBipartiteTorusPairing`,
  `ncBipartiteKleinPairingSlice`, `ncBipartiteKleinPairingLiteral`, `ncBipartiteKleinPairing`:
  bipartite symmetric, toroidal, and Klein bottle non-crossing annular pairings (Definition 12),
  together with `DecidablePred` instances and parameter-range bounds.
- `bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing`,
  `bipartiteOrientableGenusOneEquivTorus`, `card_bipartiteOrientableRibbonGraphs_one`: Proposition 8
  orientable genus-`1` equality `ã_{1,p}(n) = NC̃_2^{T,p}(2n)` and equivalence.
- `bipartiteNonorientableGenusOneEquivSymAnnular`, `card_bipartiteNonorientableRibbonGraphs_one`:
  Proposition 8 projective-plane bijection `b̃_{1,p}(n) ≃ NC̃_2^{δ,p}(2n, -2n)` and the Remark
  cardinality identity.
- `bipartiteNonorientableGenusTwoEquivKlein`, `card_bipartiteNonorientableRibbonGraphs_two`:
  Proposition 8 Klein bottle bijection `b̃_{2,p}(n) ≃ NC̃_2^{K,p}(2n)`.
- `erratum3Witness`, `card_bipartiteNonorientableRibbonGraphs_two_three`,
  `card_ncBipartiteKleinPairingLiteral_one_three`,
  `card_bipartiteNonorientableRibbonGraphs_two_three_gt_literal`: `n = 3, p = 1` (`2n = 6`) witness
  separating the literal `1 ≤ u < v < 2n` Klein pairing union from `b̃_{2,1}(3)`.
- `fig11aPairing`, `fig7Tau1_mem_bipartiteNonorientableRibbonGraphs`,
  `fig7Tau1_mul_tau0_mem_ncBipartiteSymAnnular`: concrete `n = 3` (`2n = 6`) witnesses from
  Figure 11.

## Source correspondence

- `AnnularPairings.tex` (`\label{s3}` §3.1, lines 921–974):
  - Definition 12 (lines 924–933): `ncBipartiteSymAnnular`, `ncBipartiteTorusPairingSlice`,
    `ncBipartiteTorusPairing`, `ncBipartiteKleinPairingSlice`, `ncBipartiteKleinPairingLiteral`,
    `ncBipartiteKleinPairing`.
  - Proposition 8 and Remark (lines 936–956):
    `bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing`,
    `bipartiteOrientableGenusOneEquivTorus`, `bipartiteNonorientableGenusOneEquivSymAnnular`,
    `card_bipartiteNonorientableRibbonGraphs_one`, `bipartiteNonorientableGenusTwoEquivKlein`,
    `card_bipartiteNonorientableRibbonGraphs_two`.
  - Figure 11 (lines 958–974): `fig11aPairing`,
    `fig7Tau1_mem_bipartiteNonorientableRibbonGraphs`,
    `fig7Tau1_mul_tau0_mem_ncBipartiteSymAnnular`.

## Formalization Notes

- Notation typos in Definition 12 (lines 928, 930): the conditions defining
  `\widetilde{\NC}_{2,u,v}^{{\rm T},p}(n)` and `\widetilde{\NC}_{2,u,v}^{{\rm K},p}(n)` write
  `\pi \in \NC_{2,u,v}^{{\rm T},p}(n)` and `\pi \in \NC_{2,u,v}^{{\rm K},p}(n)` on the right-hand
  side, referring to `\NC_{2,u,v}^{\rm T}(n)` (Definition 8) and `\NC_{2,u,v}^{\rm K}(n)`
  (Definition 9).
- Statement discrepancy in Definition 12 and Proposition 8 (lines 925, 931, 941): inheriting the
  strict upper bound `1 ≤ u < v < n` from Definition 9 excludes the `v = n` slice. At `n = 3, p = 1`
  (`2n = 6`), `erratum3Witness` (`(1, -4)(-1, 4)(2, 6)(-2, -6)(3, 5)(-3, -5)`) belongs to
  `b̃_{2,1}(3)`, and `erratum3Witness * tau0 6` lies in `ncBipartiteKleinPairingSlice 1 3 1 5`
  (`u = 2, v = 6 = 2n`), so it lies outside `ncBipartiteKleinPairingLiteral 1 3` (which has
  cardinality `2 < 3 = |b̃_{2,1}(3)|`). Allowing `1 ≤ u < v ≤ 2n` (`u < v` in `Fin (2 * n)`,
  `ncBipartiteKleinPairing p n`) restores the bijection `b̃_{2,p}(n) ≃ NC̃_2^{K,p}(2n)`.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Bipartition Preservation and Orbit-Count Bridge Helpers -/

section BipartiteHelpers

private theorem mem_iff_of_image_subset_of_card_eq {α : Type*} [Fintype α]
    (f : Equiv.Perm α) {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hcard : (Finset.univ.filter P).card = (Finset.univ.filter Q).card)
    (hmap : ∀ a, P a → Q (f a)) (a : α) : Q (f a) ↔ P a := by
  classical
  let sP := (Finset.univ : Finset α).filter P
  let sQ := (Finset.univ : Finset α).filter Q
  have hsub : sP.image f ⊆ sQ := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmap z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ f.injective]; exact hcard.symm.le)
  refine ⟨fun hfa ↦ ?_, hmap a⟩
  have hmem : f a ∈ sP.image f := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfa⟩
  rcases Finset.mem_image.1 hmem with ⟨z, hz, hza⟩
  rw [← f.injective hza]; exact (Finset.mem_filter.1 hz).2

private theorem card_isPosWhite_eq_card_isPosBlack (n : ℕ) :
    ((Finset.univ : Finset (Fin (2 * n) × Bool)).filter (isPosWhite n)).card =
      ((Finset.univ : Finset (Fin (2 * n) × Bool)).filter (isPosBlack n)).card := by
  let sW := (Finset.univ : Finset (Fin (2 * n) × Bool)).filter (isPosWhite n)
  let sB := (Finset.univ : Finset (Fin (2 * n) × Bool)).filter (isPosBlack n)
  have hWB : sW.image (tau0 (2 * n)) ⊆ sB := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isPosBlack_tau0_iff n z).2 ((isPosWhite_iff n z).1 (Finset.mem_filter.1 hz).2)⟩
  have hBW : sB.image (tau0 (2 * n)) ⊆ sW := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isPosWhite_tau0_iff n z).2 (Finset.mem_filter.1 hz).2⟩
  have h1 := Finset.card_le_card hWB
  have h2 := Finset.card_le_card hBW
  rw [Finset.card_image_of_injective _ (tau0 (2 * n)).injective] at h1 h2
  exact le_antisymm h1 h2

/-- `tildeOne (2 * n)` swaps black (`B(n)`) and white (`W(n)`) quarter-edges. -/
theorem isPosBlack_tildeOne_iff (n : ℕ) (a : Fin (2 * n) × Bool) :
    isPosBlack n (tildeOne (2 * n) a) ↔ ¬ isPosBlack n a := by
  rw [← tau2_mul_tau0_eq_tildeOne, Equiv.Perm.mul_apply, isPosBlack_tau2_iff, isPosBlack_tau0_iff]

/-- Any permutation mapping `W(n)` into `B(n)` maps `B(n)` onto `W(n)` and `W(n)` onto `B(n)`. -/
theorem isPosBlack_perm_iff_isPosWhite_of_white {n : ℕ} {π : Equiv.Perm (Fin (2 * n) × Bool)}
    (hW : ∀ a, isPosWhite n a → isPosBlack n (π a)) (a : Fin (2 * n) × Bool) :
    isPosBlack n (π a) ↔ isPosWhite n a :=
  mem_iff_of_image_subset_of_card_eq π (card_isPosWhite_eq_card_isPosBlack n) hW a

/-- Any permutation mapping `B(n)` into `B(n)` preserves `B(n)`. -/
theorem isPosBlack_perm_iff_of_black {n : ℕ} {τ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hB : ∀ a, isPosBlack n a → isPosBlack n (τ a)) (a : Fin (2 * n) × Bool) :
    isPosBlack n (τ a) ↔ isPosBlack n a :=
  mem_iff_of_image_subset_of_card_eq τ rfl hB a

/-- Any permutation on `Fin (2 * n)` mapping odd 0-based indices into even 0-based indices sends
even indices to odd ones and conversely. -/
theorem even_perm_iff_odd_of_odd {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) (a : Fin (2 * n)) :
    Even (π a).1 ↔ Odd a.1 := by
  classical
  have hcard : ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Odd x.1).card =
      ((Finset.univ : Finset (Fin (2 * n))).filter fun x ↦ Even x.1).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact ((Fintype.card_congr (oddFinEquiv n)).symm.trans (Fintype.card_fin n)).trans
      ((Fintype.card_congr (evenFinEquiv n)).symm.trans (Fintype.card_fin n)).symm
  exact mem_iff_of_image_subset_of_card_eq π hcard hodd a

/-- If `π` maps every white quarter-edge `W(n)` into `B(n)`, then `π⁻¹ * tildeOne (2 * n)`
preserves `B(n)`. -/
theorem isPosBlack_inv_mul_tildeOne_iff_of_white {n : ℕ}
    {π : Equiv.Perm (Fin (2 * n) × Bool)}
    (hW : ∀ a, isPosWhite n a → isPosBlack n (π a)) (a : Fin (2 * n) × Bool) :
    isPosBlack n ((π⁻¹ * tildeOne (2 * n)) a) ↔ isPosBlack n a := by
  have hπ := isPosBlack_perm_iff_isPosWhite_of_white hW
  have hinv : ∀ b, isPosBlack n (π⁻¹ b) ↔ ¬ isPosBlack n b := fun b ↦ by
    have hb := hπ (π⁻¹ b)
    rw [isPosWhite_iff, show π (π⁻¹ b) = b from by simp] at hb
    exact (not_iff_comm.1 hb.symm).symm
  rw [Equiv.Perm.mul_apply, hinv, isPosBlack_tildeOne_iff, not_not]

private def whiteToBlackEquiv (n : ℕ) :
    {x : Fin (2 * n) × Bool // isPosWhite n x} ≃
      {x : Fin (2 * n) × Bool // isPosBlack n x} where
  toFun x := ⟨tau0 (2 * n) x.1, (isPosBlack_tau0_iff n x.1).2 ((isPosWhite_iff n x.1).1 x.2)⟩
  invFun x := ⟨tau0 (2 * n) x.1, (isPosWhite_tau0_iff n x.1).2 x.2⟩
  left_inv x := Subtype.ext (tau0_involutive (2 * n) x.1)
  right_inv x := Subtype.ext (tau0_involutive (2 * n) x.1)

private def isPosBlack_finEquiv (n : ℕ) :
    Fin (2 * n) ≃ {x : Fin (2 * n) × Bool // isPosBlack n x} where
  toFun i := ⟨(i, decide (Even i.1)), by simp⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl ((isPosBlack_iff n x.1).1 x.2).symm)

private theorem range_of_isPosBlack_orbitCount {p n : ℕ} (hn : 0 < n)
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hW : ∀ a, isPosWhite n a → isPosBlack n (π a))
    (hc : ∀ h : (∀ a, isPosBlack n ((π⁻¹ * tildeOne (2 * n)) a) ↔ isPosBlack n a),
      TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a) h) =
        2 * p) : 1 ≤ p ∧ p ≤ n := by
  let _ : Nonempty {a : Fin (2 * n) × Bool // isPosBlack n a} :=
    ⟨isPosBlack_finEquiv n ⟨0, by omega⟩⟩
  let σ := (π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
    (isPosBlack_inv_mul_tildeOne_iff_of_white hW)
  have h1 : 1 ≤ TauCeti.orbitCount σ := Equiv.Perm.orbitCount_pos σ
  have h2 : TauCeti.orbitCount σ ≤ 2 * n := by
    have hle := σ.orbitCount_le_card
    rwa [Nat.card_eq_fintype_card, ← Fintype.card_congr (isPosBlack_finEquiv n),
      Fintype.card_fin] at hle
  have hcnt := hc (isPosBlack_inv_mul_tildeOne_iff_of_white hW)
  change TauCeti.orbitCount σ = 2 * p at hcnt
  omega

/-- Under the correspondence `π = τ₁ * tau0 (2 * n)` with `τ₁` a perfect matching, the black
boundary cycle count `#((π⁻¹ * tildeOne (2 * n))|_{B(n)})` equals the white boundary cycle count
`#((tau2 (2 * n) * τ₁)|_{W(n)})`. -/
theorem orbitCount_inv_mul_tildeOne_subtype_isPosBlack {n : ℕ}
    {π τ₁ : Equiv.Perm (Fin (2 * n) × Bool)} (hπτ : π = τ₁ * tau0 (2 * n))
    (hpm : TauCeti.IsPerfectMatching τ₁)
    (hpresB : ∀ a, isPosBlack n ((π⁻¹ * tildeOne (2 * n)) a) ↔ isPosBlack n a)
    (hpresW : ∀ a, isPosWhite n ((tau2 (2 * n) * τ₁) a) ↔ isPosWhite n a) :
    TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm
        (p := fun a ↦ isPosBlack n a) hpresB) =
      TauCeti.orbitCount ((tau2 (2 * n) * τ₁).subtypePerm
        (p := fun a ↦ isPosWhite n a) hpresW) := by
  subst hπτ
  have hinvτ₁ : τ₁⁻¹ = τ₁ :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hpm.apply_apply x])
  have hconj : (whiteToBlackEquiv n).permCongr
      (((tau2 (2 * n) * τ₁).subtypePerm (p := fun a ↦ isPosWhite n a) hpresW)⁻¹) =
      (((τ₁ * tau0 (2 * n))⁻¹ * tildeOne (2 * n)).subtypePerm
        (p := fun a ↦ isPosBlack n a) hpresB) := by
    ext1 y; apply Subtype.ext
    have h1 : (((tau2 (2 * n) * τ₁).subtypePerm (p := fun a ↦ isPosWhite n a) hpresW)⁻¹
        ((whiteToBlackEquiv n).symm y)).1 =
        (tau2 (2 * n) * τ₁)⁻¹ (tau0 (2 * n) y.1) := by
      apply (tau2 (2 * n) * τ₁).injective
      have hsub := ((tau2 (2 * n) * τ₁).subtypePerm (p := fun a ↦ isPosWhite n a)
        hpresW).apply_symm_apply ((whiteToBlackEquiv n).symm y)
      exact (congrArg Subtype.val hsub).trans (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl)
    change tau0 (2 * n)
      (((tau2 (2 * n) * τ₁).subtypePerm (p := fun a ↦ isPosWhite n a) hpresW)⁻¹
        ((whiteToBlackEquiv n).symm y)).1 =
      ((τ₁ * tau0 (2 * n))⁻¹ * tildeOne (2 * n)) y.1
    rw [h1, mul_inv_rev, mul_inv_rev, tau0_inv, tau2_inv, hinvτ₁, ← tau2_mul_tau0_eq_tildeOne]
    simp only [Equiv.Perm.mul_apply]
  rw [← hconj, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_inv]

end BipartiteHelpers

/-! ### Definition 12: Bipartite Non-Crossing Annular Pairings -/

section Definition12

/-- **Definition 12 (`NC̃_2^{δ,p}(2n, -2n)`, bipartite symmetric non-crossing annular pairings)**:
symmetric non-crossing annular pairings `π ∈ NC_2^δ(2n, -2n)` sending white quarter-edges `W(n)`
to black quarter-edges `B(n)` such that `(π⁻¹ * tildeOne (2 * n))|_{B(n)}` has `2 * p` cycles. -/
@[expose] def ncBipartiteSymAnnular (p n : ℕ) : Set (Equiv.Perm (Fin (2 * n) × Bool)) :=
  {π : Equiv.Perm (Fin (2 * n) × Bool) | π ∈ ncPairingSymAnnular (2 * n) ∧
    ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
      TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
        (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p}

/-- Definitional equality for `ncBipartiteSymAnnular`. -/
theorem ncBipartiteSymAnnular_def (p n : ℕ) :
    ncBipartiteSymAnnular p n =
      {π : Equiv.Perm (Fin (2 * n) × Bool) | π ∈ ncPairingSymAnnular (2 * n) ∧
        ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
          TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
            (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p} := rfl

/-- Membership characterization for `ncBipartiteSymAnnular`. -/
@[simp, grind =]
theorem mem_ncBipartiteSymAnnular_iff {p n : ℕ} {π : Equiv.Perm (Fin (2 * n) × Bool)} :
    π ∈ ncBipartiteSymAnnular p n ↔
      π ∈ ncPairingSymAnnular (2 * n) ∧
        (∀ a, isPosWhite n a → isPosBlack n (π a)) ∧
        ∀ h : (∀ a, isPosBlack n ((π⁻¹ * tildeOne (2 * n)) a) ↔ isPosBlack n a),
          TauCeti.orbitCount
            ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a) h) = 2 * p :=
  ⟨fun ⟨hm, hW, hc⟩ ↦ ⟨hm, hW, fun _ ↦ hc⟩, fun ⟨hm, hW, hc⟩ ↦ ⟨hm, hW, hc _⟩⟩

/-- Decidability of membership in `ncBipartiteSymAnnular`. -/
instance instDecidablePredMemNcBipartiteSymAnnular (p n : ℕ) :
    DecidablePred (· ∈ ncBipartiteSymAnnular p n) := fun π ↦
  decidable_of_iff (π ∈ ncPairingSymAnnular (2 * n) ∧
      ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
        computedOrbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
          (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p)
    (by
      dsimp only; rw [mem_ncBipartiteSymAnnular_iff]; constructor
      · rintro ⟨hm, hW, hc⟩; exact ⟨hm, hW, fun _ ↦ by rwa [← computedOrbitCount_eq_orbitCount]⟩
      · rintro ⟨hm, hW, hc⟩; exact ⟨hm, hW, by rw [computedOrbitCount_eq_orbitCount]; exact hc _⟩)

/-- Any element of `ncBipartiteSymAnnular p n` forces `0 < n` and `1 ≤ p ≤ n`. -/
theorem pos_and_range_of_mem_ncBipartiteSymAnnular {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteSymAnnular p n) :
    0 < n ∧ 1 ≤ p ∧ p ≤ n := by
  obtain ⟨hSym, hW, hc⟩ := mem_ncBipartiteSymAnnular_iff.1 hπ
  have hne : Nonempty (Fin (2 * n) × Bool) := (mem_ncPairingSymAnnular_iff.1 hSym).1.nonempty
  have hn : 0 < n := by have := (Classical.arbitrary (Fin (2 * n) × Bool)).1.isLt; omega
  exact ⟨hn, range_of_isPosBlack_orbitCount hn hW hc⟩

/-- **Definition 12 (`NC̃_{2,u,v}^{T,p}(2n)`, bipartite toroidal annular pairing slice)**:
elements of `ncTorusPairingSlice (2 * n) u v` mapping odd 0-based indices (`2[n]`) to even
0-based indices (`2[n] - 1`) such that `(π⁻¹ * finRotate (2 * n))|_{Even}` has `p` cycles. -/
@[expose] def ncBipartiteTorusPairingSlice (p n : ℕ) (u v : Fin (2 * n)) :
    Set (Equiv.Perm (Fin (2 * n))) :=
  {π : Equiv.Perm (Fin (2 * n)) | π ∈ ncTorusPairingSlice (2 * n) u v ∧
    ∃ hodd : (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1),
      TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
        (even_inv_mul_finRotate_iff_of_odd hodd)) = p}

/-- Definitional equality for `ncBipartiteTorusPairingSlice`. -/
theorem ncBipartiteTorusPairingSlice_def (p n : ℕ) (u v : Fin (2 * n)) :
    ncBipartiteTorusPairingSlice p n u v =
      {π : Equiv.Perm (Fin (2 * n)) | π ∈ ncTorusPairingSlice (2 * n) u v ∧
        ∃ hodd : (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1),
          TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
            (even_inv_mul_finRotate_iff_of_odd hodd)) = p} := rfl

/-- Membership characterization for `ncBipartiteTorusPairingSlice`. -/
@[simp, grind =]
theorem mem_ncBipartiteTorusPairingSlice_iff {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ ncBipartiteTorusPairingSlice p n u v ↔
      π ∈ ncTorusPairingSlice (2 * n) u v ∧ (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1) ∧
        ∀ h : (∀ a : Fin (2 * n), Even ((π⁻¹ * finRotate (2 * n)) a).1 ↔ Even a.1),
          TauCeti.orbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1) h) =
            p :=
  ⟨fun ⟨hm, ho, hc⟩ ↦ ⟨hm, ho, fun _ ↦ hc⟩, fun ⟨hm, ho, hc⟩ ↦ ⟨hm, ho, hc _⟩⟩

/-- Decidability of membership in `ncBipartiteTorusPairingSlice`. -/
instance instDecidablePredMemNcBipartiteTorusPairingSlice (p n : ℕ) (u v : Fin (2 * n)) :
    DecidablePred (· ∈ ncBipartiteTorusPairingSlice p n u v) := fun π ↦
  decidable_of_iff (π ∈ ncTorusPairingSlice (2 * n) u v ∧
      ∃ hodd : (∀ a : Fin (2 * n), Odd a.1 → Even (π a).1),
        computedOrbitCount ((π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
          (even_inv_mul_finRotate_iff_of_odd hodd)) = p)
    (by
      dsimp only; rw [mem_ncBipartiteTorusPairingSlice_iff]; constructor
      · rintro ⟨hm, ho, hc⟩; exact ⟨hm, ho, fun _ ↦ by rwa [← computedOrbitCount_eq_orbitCount]⟩
      · rintro ⟨hm, ho, hc⟩; exact ⟨hm, ho, by rw [computedOrbitCount_eq_orbitCount]; exact hc _⟩)

/-- For any `π ∈ ncBipartiteTorusPairingSlice p n u v` with `u < v`, the difference `v - u` is
automatically odd because `π u = v` swaps parity. -/
theorem odd_sub_of_mem_ncBipartiteTorusPairingSlice {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ ncBipartiteTorusPairingSlice p n u v)
    (huv : u < v) : Odd (v.1 - u.1) := by
  obtain ⟨hslice, hodd, _⟩ := mem_ncBipartiteTorusPairingSlice_iff.1 hπ
  have hπu : π u = v := (mem_ncTorusPairingSlice_iff.1 hslice).2.1
  have hpar := even_perm_iff_odd_of_odd hodd u
  rw [hπu] at hpar
  have huv' : u.1 < v.1 := huv
  rcases Nat.even_or_odd u.1 with heu | hou
  · have hov : Odd v.1 := by
      by_contra hnov
      have hev := Nat.not_odd_iff_even.1 hnov
      exact (Nat.not_even_iff_odd.2 (hpar.1 hev)) heu
    rcases heu with ⟨k, hk⟩; rcases hov with ⟨l, hl⟩; exact ⟨l - k, by omega⟩
  · have hev : Even v.1 := hpar.2 hou
    rcases hou with ⟨k, hk⟩; rcases hev with ⟨l, hl⟩; exact ⟨l - k - 1, by omega⟩

/-- Any element of `ncBipartiteTorusPairingSlice p n u v` forces `0 < n` and `1 ≤ p ≤ n`. -/
theorem pos_and_range_of_mem_ncBipartiteTorusPairingSlice {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ ncBipartiteTorusPairingSlice p n u v) :
    0 < n ∧ 1 ≤ p ∧ p ≤ n := by
  have hn : 0 < n := by have := u.isLt; omega
  obtain ⟨_, hodd, hc⟩ := mem_ncBipartiteTorusPairingSlice_iff.1 hπ
  let _ : Nonempty {a : Fin (2 * n) // Even a.1} := ⟨evenFinEquiv n ⟨0, hn⟩⟩
  let σ := (π⁻¹ * finRotate (2 * n)).subtypePerm (p := fun a ↦ Even a.1)
    (even_inv_mul_finRotate_iff_of_odd hodd)
  have h1 : 1 ≤ TauCeti.orbitCount σ := Equiv.Perm.orbitCount_pos σ
  have h2 : TauCeti.orbitCount σ ≤ n := by
    have hle := σ.orbitCount_le_card
    rwa [Nat.card_eq_fintype_card, ← Fintype.card_congr (evenFinEquiv n),
      Fintype.card_fin] at hle
  have hcnt := hc (even_inv_mul_finRotate_iff_of_odd hodd)
  change TauCeti.orbitCount σ = p at hcnt
  omega

/-- **Definition 12 (`NC̃_2^{T,p}(2n)`, bipartite toroidal non-crossing annular pairings)**:
union of `ncBipartiteTorusPairingSlice p n u v` over `0 ≤ u < v` with `v + 1 < 2 * n` and
`Odd (v.1 - u.1)`. -/
@[expose] def ncBipartiteTorusPairing (p n : ℕ) : Set (Equiv.Perm (Fin (2 * n))) :=
  {π : Equiv.Perm (Fin (2 * n)) |
    ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Odd (v.1 - u.1) ∧
      π ∈ ncBipartiteTorusPairingSlice p n u v}

/-- Definitional equality for `ncBipartiteTorusPairing`. -/
theorem ncBipartiteTorusPairing_def (p n : ℕ) :
    ncBipartiteTorusPairing p n =
      {π : Equiv.Perm (Fin (2 * n)) |
        ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Odd (v.1 - u.1) ∧
          π ∈ ncBipartiteTorusPairingSlice p n u v} := rfl

/-- Membership characterization for `ncBipartiteTorusPairing`. -/
@[simp, grind =]
theorem mem_ncBipartiteTorusPairing_iff {p n : ℕ} {π : Equiv.Perm (Fin (2 * n))} :
    π ∈ ncBipartiteTorusPairing p n ↔
      ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Odd (v.1 - u.1) ∧
        π ∈ ncBipartiteTorusPairingSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncBipartiteTorusPairing`. -/
instance instDecidablePredMemNcBipartiteTorusPairing (p n : ℕ) :
    DecidablePred (· ∈ ncBipartiteTorusPairing p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin (2 * n), ∃ v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Odd (v.1 - u.1) ∧
      π ∈ ncBipartiteTorusPairingSlice p n u v)
    mem_ncBipartiteTorusPairing_iff.symm

/-- Any element of `ncBipartiteTorusPairing p n` forces `0 < n` and `1 ≤ p ≤ n`. -/
theorem pos_and_range_of_mem_ncBipartiteTorusPairing {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} (hπ : π ∈ ncBipartiteTorusPairing p n) :
    0 < n ∧ 1 ≤ p ∧ p ≤ n := by
  obtain ⟨_, _, _, _, _, hslice⟩ := mem_ncBipartiteTorusPairing_iff.1 hπ
  exact pos_and_range_of_mem_ncBipartiteTorusPairingSlice hslice

/-- **Definition 12 (`NC̃_{2,u,v}^{K,p}(2n)`, bipartite Klein bottle annular pairing slice)**:
elements of `ncKleinPairingSlice (2 * n) u v` sending white quarter-edges `W(n)` to black
quarter-edges `B(n)` such that `(π⁻¹ * tildeOne (2 * n))|_{B(n)}` has `2 * p` cycles. -/
@[expose] def ncBipartiteKleinPairingSlice (p n : ℕ) (u v : Fin (2 * n)) :
    Set (Equiv.Perm (Fin (2 * n) × Bool)) :=
  {π : Equiv.Perm (Fin (2 * n) × Bool) | π ∈ ncKleinPairingSlice (2 * n) u v ∧
    ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
      TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
        (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p}

/-- Definitional equality for `ncBipartiteKleinPairingSlice`. -/
theorem ncBipartiteKleinPairingSlice_def (p n : ℕ) (u v : Fin (2 * n)) :
    ncBipartiteKleinPairingSlice p n u v =
      {π : Equiv.Perm (Fin (2 * n) × Bool) | π ∈ ncKleinPairingSlice (2 * n) u v ∧
        ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
          TauCeti.orbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
            (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p} := rfl

/-- Membership characterization for `ncBipartiteKleinPairingSlice`. -/
@[simp, grind =]
theorem mem_ncBipartiteKleinPairingSlice_iff {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} :
    π ∈ ncBipartiteKleinPairingSlice p n u v ↔
      π ∈ ncKleinPairingSlice (2 * n) u v ∧
        (∀ a, isPosWhite n a → isPosBlack n (π a)) ∧
        ∀ h : (∀ a, isPosBlack n ((π⁻¹ * tildeOne (2 * n)) a) ↔ isPosBlack n a),
          TauCeti.orbitCount
            ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a) h) = 2 * p :=
  ⟨fun ⟨hm, hW, hc⟩ ↦ ⟨hm, hW, fun _ ↦ hc⟩, fun ⟨hm, hW, hc⟩ ↦ ⟨hm, hW, hc _⟩⟩

/-- Decidability of membership in `ncBipartiteKleinPairingSlice`. -/
instance instDecidablePredMemNcBipartiteKleinPairingSlice (p n : ℕ) (u v : Fin (2 * n)) :
    DecidablePred (· ∈ ncBipartiteKleinPairingSlice p n u v) := fun π ↦
  decidable_of_iff (π ∈ ncKleinPairingSlice (2 * n) u v ∧
      ∃ hW : (∀ a, isPosWhite n a → isPosBlack n (π a)),
        computedOrbitCount ((π⁻¹ * tildeOne (2 * n)).subtypePerm (p := fun a ↦ isPosBlack n a)
          (isPosBlack_inv_mul_tildeOne_iff_of_white hW)) = 2 * p)
    (by
      dsimp only; rw [mem_ncBipartiteKleinPairingSlice_iff]; constructor
      · rintro ⟨hm, hW, hc⟩; exact ⟨hm, hW, fun _ ↦ by rwa [← computedOrbitCount_eq_orbitCount]⟩
      · rintro ⟨hm, hW, hc⟩; exact ⟨hm, hW, by rw [computedOrbitCount_eq_orbitCount]; exact hc _⟩)

/-- For any `π ∈ ncBipartiteKleinPairingSlice p n u v` with `u < v`, the difference `v - u` is
automatically even because `π (u, true) = (v, false)` flips sign while swapping `B(n)` and
`W(n)`. -/
theorem even_sub_of_mem_ncBipartiteKleinPairingSlice {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteKleinPairingSlice p n u v)
    (huv : u < v) : Even (v.1 - u.1) := by
  obtain ⟨hslice, hW, _⟩ := mem_ncBipartiteKleinPairingSlice_iff.1 hπ
  have hπu : π (u, true) = (v, false) := (mem_ncKleinPairingSlice_iff.1 hslice).2.1
  have hpar := isPosBlack_perm_iff_isPosWhite_of_white hW (u, true)
  rw [hπu, isPosWhite_iff, isPosBlack_iff, isPosBlack_iff] at hpar
  have hev_iff : Even v.1 ↔ Even u.1 := by
    rcases Nat.even_or_odd u.1 with hu | hu <;> rcases Nat.even_or_odd v.1 with hv | hv
    · exact iff_of_true hv hu
    · simp only [decide_eq_true hu, decide_eq_false (Nat.not_even_iff_odd.2 hv)] at hpar
      simp at hpar
    · simp only [decide_eq_false (Nat.not_even_iff_odd.2 hu), decide_eq_true hv] at hpar
      simp at hpar
    · exact iff_of_false (Nat.not_even_iff_odd.2 hv) (Nat.not_even_iff_odd.2 hu)
  have huv' : u.1 < v.1 := huv
  rcases Nat.even_or_odd u.1 with heu | hou
  · rcases heu with ⟨k, hk⟩; rcases hev_iff.2 ⟨k, hk⟩ with ⟨l, hl⟩; exact ⟨l - k, by omega⟩
  · have hov : Odd v.1 := Nat.not_even_iff_odd.1 fun hv ↦ Nat.not_even_iff_odd.2 hou (hev_iff.1 hv)
    rcases hou with ⟨k, hk⟩; rcases hov with ⟨l, hl⟩; exact ⟨l - k, by omega⟩

/-- Any element of `ncBipartiteKleinPairingSlice p n u v` forces `0 < n` and `1 ≤ p ≤ n`. -/
theorem pos_and_range_of_mem_ncBipartiteKleinPairingSlice {p n : ℕ} {u v : Fin (2 * n)}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteKleinPairingSlice p n u v) :
    0 < n ∧ 1 ≤ p ∧ p ≤ n := by
  have hn : 0 < n := by have := u.isLt; omega
  obtain ⟨_, hW, hc⟩ := mem_ncBipartiteKleinPairingSlice_iff.1 hπ
  exact ⟨hn, range_of_isPosBlack_orbitCount hn hW hc⟩

/-- Strict-upper-bound union `⋃_{1 ≤ u < v < 2n, v - u even} NC̃_{2,u,v}^{K,p}(2n)` (literal
indexing of Definition 12, excluding `v = 2 * n`). -/
@[expose] def ncBipartiteKleinPairingLiteral (p n : ℕ) :
    Set (Equiv.Perm (Fin (2 * n) × Bool)) :=
  {π : Equiv.Perm (Fin (2 * n) × Bool) |
    ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Even (v.1 - u.1) ∧
      π ∈ ncBipartiteKleinPairingSlice p n u v}

/-- Definitional equality for `ncBipartiteKleinPairingLiteral`. -/
theorem ncBipartiteKleinPairingLiteral_def (p n : ℕ) :
    ncBipartiteKleinPairingLiteral p n =
      {π : Equiv.Perm (Fin (2 * n) × Bool) |
        ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Even (v.1 - u.1) ∧
          π ∈ ncBipartiteKleinPairingSlice p n u v} := rfl

/-- Membership characterization for `ncBipartiteKleinPairingLiteral`. -/
@[simp, grind =]
theorem mem_ncBipartiteKleinPairingLiteral_iff {p n : ℕ} {π : Equiv.Perm (Fin (2 * n) × Bool)} :
    π ∈ ncBipartiteKleinPairingLiteral p n ↔
      ∃ u v : Fin (2 * n), u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Even (v.1 - u.1) ∧
        π ∈ ncBipartiteKleinPairingSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncBipartiteKleinPairingLiteral`. -/
instance instDecidablePredMemNcBipartiteKleinPairingLiteral (p n : ℕ) :
    DecidablePred (· ∈ ncBipartiteKleinPairingLiteral p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin (2 * n), ∃ v : Fin (2 * n),
      u < v ∧ (v : ℕ) + 1 < 2 * n ∧ Even (v.1 - u.1) ∧
        π ∈ ncBipartiteKleinPairingSlice p n u v)
    mem_ncBipartiteKleinPairingLiteral_iff.symm

/-- **Definition 12 (`NC̃_2^{K,p}(2n)`, bipartite Klein bottle non-crossing annular pairings)**:
the repaired union `⋃_{1 ≤ u < v ≤ 2n, v - u even} NC̃_{2,u,v}^{K,p}(2n)` over all `u < v` in
`Fin (2 * n)` (including `v = 2 * n - 1`, i.e., `v = 2n` in 1-based indexing). -/
@[expose] def ncBipartiteKleinPairing (p n : ℕ) : Set (Equiv.Perm (Fin (2 * n) × Bool)) :=
  {π : Equiv.Perm (Fin (2 * n) × Bool) |
    ∃ u v : Fin (2 * n), u < v ∧ Even (v.1 - u.1) ∧
      π ∈ ncBipartiteKleinPairingSlice p n u v}

/-- Definitional equality for `ncBipartiteKleinPairing`. -/
theorem ncBipartiteKleinPairing_def (p n : ℕ) :
    ncBipartiteKleinPairing p n =
      {π : Equiv.Perm (Fin (2 * n) × Bool) |
        ∃ u v : Fin (2 * n), u < v ∧ Even (v.1 - u.1) ∧
          π ∈ ncBipartiteKleinPairingSlice p n u v} := rfl

/-- Membership characterization for `ncBipartiteKleinPairing`. -/
@[simp, grind =]
theorem mem_ncBipartiteKleinPairing_iff {p n : ℕ} {π : Equiv.Perm (Fin (2 * n) × Bool)} :
    π ∈ ncBipartiteKleinPairing p n ↔
      ∃ u v : Fin (2 * n), u < v ∧ Even (v.1 - u.1) ∧
        π ∈ ncBipartiteKleinPairingSlice p n u v := Iff.rfl

/-- Decidability of membership in `ncBipartiteKleinPairing`. -/
instance instDecidablePredMemNcBipartiteKleinPairing (p n : ℕ) :
    DecidablePred (· ∈ ncBipartiteKleinPairing p n) := fun π ↦
  decidable_of_iff
    (∃ u : Fin (2 * n), ∃ v : Fin (2 * n),
      u < v ∧ Even (v.1 - u.1) ∧ π ∈ ncBipartiteKleinPairingSlice p n u v)
    mem_ncBipartiteKleinPairing_iff.symm

/-- Any element of `ncBipartiteKleinPairing p n` forces `0 < n` and `1 ≤ p ≤ n`. -/
theorem pos_and_range_of_mem_ncBipartiteKleinPairing {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteKleinPairing p n) :
    0 < n ∧ 1 ≤ p ∧ p ≤ n := by
  obtain ⟨_, _, _, _, hslice⟩ := mem_ncBipartiteKleinPairing_iff.1 hπ
  exact pos_and_range_of_mem_ncBipartiteKleinPairingSlice hslice

end Definition12

/-! ### Proposition 8 and Remark: Bipartite Ribbon Graph Bijections -/

section Proposition8

/-- **Proposition 8 (Orientable genus `1`)**: as subsets of `Equiv.Perm (Fin (2 * n))`, the
bipartite toroidal ribbon graphs `ã_{1,p}(n)` coincide with the bipartite toroidal non-crossing
annular pairings `NC̃_2^{T,p}(2n)`. -/
theorem bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing (p n : ℕ) :
    bipartiteOrientableRibbonGraphs 1 p n = ncBipartiteTorusPairing p n := by
  ext π; constructor
  · intro hπ
    obtain ⟨hO, hodd, hc⟩ := mem_bipartiteOrientableRibbonGraphs_iff.1 hπ
    have hT : π ∈ ncTorusPairing (2 * n) :=
      orientableRibbonGraphs_one_eq_ncTorusPairing (2 * n) ▸ hO
    obtain ⟨u, v, huv, hv, hslice⟩ := mem_ncTorusPairing_iff.1 hT
    have hbip : π ∈ ncBipartiteTorusPairingSlice p n u v :=
      mem_ncBipartiteTorusPairingSlice_iff.2 ⟨hslice, hodd, hc⟩
    exact mem_ncBipartiteTorusPairing_iff.2
      ⟨u, v, huv, hv, odd_sub_of_mem_ncBipartiteTorusPairingSlice hbip huv, hbip⟩
  · intro hπ
    obtain ⟨u, v, huv, hv, _, hbip⟩ := mem_ncBipartiteTorusPairing_iff.1 hπ
    obtain ⟨hslice, hodd, hc⟩ := mem_ncBipartiteTorusPairingSlice_iff.1 hbip
    have hT : π ∈ ncTorusPairing (2 * n) := mem_ncTorusPairing_iff.2 ⟨u, v, huv, hv, hslice⟩
    have hO : π ∈ orientableRibbonGraphs 1 (2 * n) :=
      (orientableRibbonGraphs_one_eq_ncTorusPairing (2 * n)).symm ▸ hT
    exact mem_bipartiteOrientableRibbonGraphs_iff.2 ⟨hO, hodd, hc⟩

/-- Equivalence `ã_{1,p}(n) ≃ NC̃_2^{T,p}(2n)` induced by the subset equality
`bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing`. -/
@[expose] def bipartiteOrientableGenusOneEquivTorus (p n : ℕ) :
    bipartiteOrientableRibbonGraphs 1 p n ≃ ncBipartiteTorusPairing p n where
  toFun π := ⟨π.1, bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing p n ▸ π.2⟩
  invFun π := ⟨π.1, (bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing p n).symm ▸ π.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `bipartiteOrientableGenusOneEquivTorus`. -/
@[simp, grind =]
theorem bipartiteOrientableGenusOneEquivTorus_apply (p n : ℕ)
    (π : bipartiteOrientableRibbonGraphs 1 p n) :
    (bipartiteOrientableGenusOneEquivTorus p n π : Equiv.Perm (Fin (2 * n))) = π.1 := by rfl

/-- Inverse evaluation of `bipartiteOrientableGenusOneEquivTorus`. -/
@[simp, grind =]
theorem bipartiteOrientableGenusOneEquivTorus_symm_apply (p n : ℕ)
    (π : ncBipartiteTorusPairing p n) :
    ((bipartiteOrientableGenusOneEquivTorus p n).symm π : Equiv.Perm (Fin (2 * n))) = π.1 := by rfl

/-- Cardinality identity `|ã_{1,p}(n)| = |NC̃_2^{T,p}(2n)|`. -/
theorem card_bipartiteOrientableRibbonGraphs_one (p n : ℕ) :
    Fintype.card (bipartiteOrientableRibbonGraphs 1 p n) =
      Fintype.card (ncBipartiteTorusPairing p n) :=
  Fintype.card_congr (bipartiteOrientableGenusOneEquivTorus p n)

private theorem mul_tau0_mem_ncBipartiteSymAnnular {p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)} (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs 1 p n) :
    τ₁ * tau0 (2 * n) ∈ ncBipartiteSymAnnular p n := by
  obtain ⟨hG, hB, hc⟩ := mem_bipartiteNonorientableRibbonGraphs_iff.1 hτ₁
  have hpm : TauCeti.IsPerfectMatching τ₁ := (mem_nonorientableRibbonGraphs_iff.1 hG).1
  have hSym : τ₁ * tau0 (2 * n) ∈ ncPairingSymAnnular (2 * n) := by
    simpa using (nonorientableGenusOneEquivSymAnnular (2 * n) ⟨τ₁, hG⟩).2
  have hW : ∀ a, isPosWhite n a → isPosBlack n ((τ₁ * tau0 (2 * n)) a) := fun a ha ↦ by
    rw [Equiv.Perm.mul_apply]
    exact hB (tau0 (2 * n) a) ((isPosBlack_tau0_iff n a).2 ((isPosWhite_iff n a).1 ha))
  refine mem_ncBipartiteSymAnnular_iff.2 ⟨hSym, hW, fun hpresB ↦ ?_⟩
  rw [orbitCount_inv_mul_tildeOne_subtype_isPosBlack rfl hpm hpresB
    (isPosWhite_tau2_mul_iff_of_black hB)]
  exact hc _

private theorem mul_tau0_mem_bipartiteNonorientableRibbonGraphs_one {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteSymAnnular p n) :
    π * tau0 (2 * n) ∈ bipartiteNonorientableRibbonGraphs 1 p n := by
  obtain ⟨hSym, hW, hc⟩ := mem_ncBipartiteSymAnnular_iff.1 hπ
  have hG : π * tau0 (2 * n) ∈ nonorientableRibbonGraphs 1 (2 * n) := by
    simpa using ((nonorientableGenusOneEquivSymAnnular (2 * n)).symm ⟨π, hSym⟩).2
  have hpm : TauCeti.IsPerfectMatching (π * tau0 (2 * n)) :=
    (mem_nonorientableRibbonGraphs_iff.1 hG).1
  have hB : ∀ x, isPosBlack n x → isPosBlack n ((π * tau0 (2 * n)) x) := fun x hx ↦ by
    rw [Equiv.Perm.mul_apply]
    exact hW (tau0 (2 * n) x) ((isPosWhite_tau0_iff n x).2 hx)
  refine mem_bipartiteNonorientableRibbonGraphs_iff.2 ⟨hG, hB, fun hpresW ↦ ?_⟩
  rw [← orbitCount_inv_mul_tildeOne_subtype_isPosBlack
    (π := π) (τ₁ := π * tau0 (2 * n))
    (by rw [mul_assoc, tau0_mul_self, mul_one]) hpm
    (isPosBlack_inv_mul_tildeOne_iff_of_white hW) hpresW]
  exact hc _

/-- **Proposition 8 (Projective plane)**: bijection `b̃_{1,p}(n) ≃ NC̃_2^{δ,p}(2n, -2n)` given in
both directions by right-multiplication by `tau0 (2 * n)`. -/
def bipartiteNonorientableGenusOneEquivSymAnnular (p n : ℕ) :
    bipartiteNonorientableRibbonGraphs 1 p n ≃ ncBipartiteSymAnnular p n where
  toFun τ₁ := ⟨τ₁.1 * tau0 (2 * n), mul_tau0_mem_ncBipartiteSymAnnular τ₁.2⟩
  invFun π := ⟨π.1 * tau0 (2 * n), mul_tau0_mem_bipartiteNonorientableRibbonGraphs_one π.2⟩
  left_inv τ₁ := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])
  right_inv π := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])

/-- Forward evaluation of `bipartiteNonorientableGenusOneEquivSymAnnular`. -/
@[simp, grind =]
theorem bipartiteNonorientableGenusOneEquivSymAnnular_apply (p n : ℕ)
    (τ₁ : bipartiteNonorientableRibbonGraphs 1 p n) :
    (bipartiteNonorientableGenusOneEquivSymAnnular p n τ₁ : Equiv.Perm (Fin (2 * n) × Bool)) =
      τ₁.1 * tau0 (2 * n) := by rfl

/-- Inverse evaluation of `bipartiteNonorientableGenusOneEquivSymAnnular`. -/
@[simp, grind =]
theorem bipartiteNonorientableGenusOneEquivSymAnnular_symm_apply (p n : ℕ)
    (π : ncBipartiteSymAnnular p n) :
    ((bipartiteNonorientableGenusOneEquivSymAnnular p n).symm π : Equiv.Perm (Fin (2 * n) × Bool)) =
      π.1 * tau0 (2 * n) := by rfl

/-- **Proposition 8 and Remark**: cardinality identity `|b̃_{1,p}(n)| = |NC̃_2^{δ,p}(2n, -2n)|`. -/
theorem card_bipartiteNonorientableRibbonGraphs_one (p n : ℕ) :
    Fintype.card (bipartiteNonorientableRibbonGraphs 1 p n) =
      Fintype.card (ncBipartiteSymAnnular p n) :=
  Fintype.card_congr (bipartiteNonorientableGenusOneEquivSymAnnular p n)

private theorem mul_tau0_mem_ncBipartiteKleinPairing {p n : ℕ}
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)} (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs 2 p n) :
    τ₁ * tau0 (2 * n) ∈ ncBipartiteKleinPairing p n := by
  obtain ⟨hG, hB, hc⟩ := mem_bipartiteNonorientableRibbonGraphs_iff.1 hτ₁
  have hpm : TauCeti.IsPerfectMatching τ₁ := (mem_nonorientableRibbonGraphs_iff.1 hG).1
  have hK : τ₁ * tau0 (2 * n) ∈ ncKleinPairing (2 * n) := by
    simpa using (nonorientableGenusTwoEquivKlein (2 * n) ⟨τ₁, hG⟩).2
  obtain ⟨u, v, huv, hslice⟩ := mem_ncKleinPairing_iff.1 hK
  have hW : ∀ a, isPosWhite n a → isPosBlack n ((τ₁ * tau0 (2 * n)) a) := fun a ha ↦ by
    rw [Equiv.Perm.mul_apply]
    exact hB (tau0 (2 * n) a) ((isPosBlack_tau0_iff n a).2 ((isPosWhite_iff n a).1 ha))
  have hbip : τ₁ * tau0 (2 * n) ∈ ncBipartiteKleinPairingSlice p n u v := by
    refine mem_ncBipartiteKleinPairingSlice_iff.2 ⟨hslice, hW, fun hpresB ↦ ?_⟩
    rw [orbitCount_inv_mul_tildeOne_subtype_isPosBlack rfl hpm hpresB
      (isPosWhite_tau2_mul_iff_of_black hB)]
    exact hc _
  exact mem_ncBipartiteKleinPairing_iff.2
    ⟨u, v, huv, even_sub_of_mem_ncBipartiteKleinPairingSlice hbip huv, hbip⟩

private theorem mul_tau0_mem_bipartiteNonorientableRibbonGraphs_two {p n : ℕ}
    {π : Equiv.Perm (Fin (2 * n) × Bool)} (hπ : π ∈ ncBipartiteKleinPairing p n) :
    π * tau0 (2 * n) ∈ bipartiteNonorientableRibbonGraphs 2 p n := by
  obtain ⟨u, v, huv, _, hbip⟩ := mem_ncBipartiteKleinPairing_iff.1 hπ
  obtain ⟨hslice, hW, hc⟩ := mem_ncBipartiteKleinPairingSlice_iff.1 hbip
  have hK : π ∈ ncKleinPairing (2 * n) := mem_ncKleinPairing_iff.2 ⟨u, v, huv, hslice⟩
  have hG : π * tau0 (2 * n) ∈ nonorientableRibbonGraphs 2 (2 * n) := by
    simpa using ((nonorientableGenusTwoEquivKlein (2 * n)).symm ⟨π, hK⟩).2
  have hpm : TauCeti.IsPerfectMatching (π * tau0 (2 * n)) :=
    (mem_nonorientableRibbonGraphs_iff.1 hG).1
  have hB : ∀ x, isPosBlack n x → isPosBlack n ((π * tau0 (2 * n)) x) := fun x hx ↦ by
    rw [Equiv.Perm.mul_apply]
    exact hW (tau0 (2 * n) x) ((isPosWhite_tau0_iff n x).2 hx)
  refine mem_bipartiteNonorientableRibbonGraphs_iff.2 ⟨hG, hB, fun hpresW ↦ ?_⟩
  rw [← orbitCount_inv_mul_tildeOne_subtype_isPosBlack
    (π := π) (τ₁ := π * tau0 (2 * n))
    (by rw [mul_assoc, tau0_mul_self, mul_one]) hpm
    (isPosBlack_inv_mul_tildeOne_iff_of_white hW) hpresW]
  exact hc _

/-- **Proposition 8 (Klein bottle)**: bijection `b̃_{2,p}(n) ≃ NC̃_2^{K,p}(2n)` (with
`1 ≤ u < v ≤ 2n` and `v - u` even) given in both directions by right-multiplication by
`tau0 (2 * n)`. -/
def bipartiteNonorientableGenusTwoEquivKlein (p n : ℕ) :
    bipartiteNonorientableRibbonGraphs 2 p n ≃ ncBipartiteKleinPairing p n where
  toFun τ₁ := ⟨τ₁.1 * tau0 (2 * n), mul_tau0_mem_ncBipartiteKleinPairing τ₁.2⟩
  invFun π := ⟨π.1 * tau0 (2 * n), mul_tau0_mem_bipartiteNonorientableRibbonGraphs_two π.2⟩
  left_inv τ₁ := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])
  right_inv π := Subtype.ext (by dsimp only; rw [mul_assoc, tau0_mul_self, mul_one])

/-- Forward evaluation of `bipartiteNonorientableGenusTwoEquivKlein`. -/
@[simp, grind =]
theorem bipartiteNonorientableGenusTwoEquivKlein_apply (p n : ℕ)
    (τ₁ : bipartiteNonorientableRibbonGraphs 2 p n) :
    (bipartiteNonorientableGenusTwoEquivKlein p n τ₁ : Equiv.Perm (Fin (2 * n) × Bool)) =
      τ₁.1 * tau0 (2 * n) := by rfl

/-- Inverse evaluation of `bipartiteNonorientableGenusTwoEquivKlein`. -/
@[simp, grind =]
theorem bipartiteNonorientableGenusTwoEquivKlein_symm_apply (p n : ℕ)
    (π : ncBipartiteKleinPairing p n) :
    ((bipartiteNonorientableGenusTwoEquivKlein p n).symm π : Equiv.Perm (Fin (2 * n) × Bool)) =
      π.1 * tau0 (2 * n) := by rfl

/-- Cardinality identity `|b̃_{2,p}(n)| = |NC̃_2^{K,p}(2n)|`. -/
theorem card_bipartiteNonorientableRibbonGraphs_two (p n : ℕ) :
    Fintype.card (bipartiteNonorientableRibbonGraphs 2 p n) =
      Fintype.card (ncBipartiteKleinPairing p n) :=
  Fintype.card_congr (bipartiteNonorientableGenusTwoEquivKlein p n)

end Proposition8

/-! ### Erratum Witness (`n = 3, p = 1`) and Figure 11 Examples -/

section Witnesses

/-- Counterexample witness `τ₁ = (1, -4)(-1, 4)(2, 6)(-2, -6)(3, 5)(-3, -5)` on `±[6]` separating
`ncBipartiteKleinPairingLiteral 1 3` (`1 ≤ u < v < 6`) from `ncBipartiteKleinPairing 1 3`
(`1 ≤ u < v ≤ 6`). -/
@[expose] def erratum3Witness : Equiv.Perm (Fin 6 × Bool) :=
  Equiv.swap (0, true) (3, false) * Equiv.swap (0, false) (3, true) *
    Equiv.swap (1, true) (5, true) * Equiv.swap (1, false) (5, false) *
    Equiv.swap (2, true) (4, true) * Equiv.swap (2, false) (4, false)

/-- `erratum3Witness` belongs to `bipartiteNonorientableRibbonGraphs 2 1 3` (`b̃_{2,1}(3)`). -/
theorem erratum3Witness_mem_bipartiteNonorientableRibbonGraphs :
    erratum3Witness ∈ bipartiteNonorientableRibbonGraphs 2 1 3 := by
  let w : Equiv.Perm (Fin (2 * 3) × Bool) := erratum3Witness
  change w ∈ bipartiteNonorientableRibbonGraphs 2 1 3
  decide

/-- `erratum3Witness * tau0 6` belongs to the `v = 6 = 2 * 3` slice
`ncBipartiteKleinPairingSlice 1 3 1 5` (`NC̃_{2,2,6}^{K,1}(6)`). -/
theorem erratum3Witness_mul_tau0_mem_ncBipartiteKleinPairingSlice :
    erratum3Witness * tau0 6 ∈ ncBipartiteKleinPairingSlice 1 3 1 5 := by
  have hmem := mul_tau0_mem_ncBipartiteKleinPairing
    erratum3Witness_mem_bipartiteNonorientableRibbonGraphs
  obtain ⟨u, v, _, _, hbip⟩ := mem_ncBipartiteKleinPairing_iff.1 hmem
  obtain ⟨hslice, _, _⟩ := mem_ncBipartiteKleinPairingSlice_iff.1 hbip
  obtain ⟨_, hπu, hbelow⟩ := mem_ncKleinPairingSlice_iff.1 hslice
  have h0 : ((erratum3Witness * tau0 (2 * 3)) (0, true)).2 = true := by decide
  have h1 : (erratum3Witness * tau0 (2 * 3)) (1, true) = (5, false) := by decide
  have hu : u = 1 := by
    rcases lt_trichotomy u 1 with hlt | rfl | hgt
    · have hu0 : u = 0 := Fin.ext (by have := u.isLt; exact Nat.lt_one_iff.1 hlt)
      subst hu0
      have hs := congrArg Prod.snd hπu
      rw [h0] at hs
      simp at hs
    · rfl
    · have h := hbelow 1 hgt
      rw [h1] at h
      simp at h
  subst hu
  have hv : v = 5 := congrArg Prod.fst (hπu.symm.trans h1)
  subst hv
  exact hbip

/-- `erratum3Witness * tau0 6` does not belong to `ncBipartiteKleinPairingLiteral 1 3` because its
unique slice has `v = 5` (`(v : ℕ) + 1 = 6`). -/
theorem erratum3Witness_mul_tau0_notMem_ncBipartiteKleinPairingLiteral :
    erratum3Witness * tau0 6 ∉ ncBipartiteKleinPairingLiteral 1 3 := by
  intro h
  obtain ⟨u, v, _, hv, _, hbip⟩ := mem_ncBipartiteKleinPairingLiteral_iff.1 h
  have h1 := (mem_ncBipartiteKleinPairingSlice_iff.1 hbip).1
  have h2 := (mem_ncBipartiteKleinPairingSlice_iff.1
    erratum3Witness_mul_tau0_mem_ncBipartiteKleinPairingSlice).1
  obtain ⟨_, rfl⟩ := eq_of_mem_ncKleinPairingSlice h1 h2
  exact absurd hv (by decide)

/-- `erratum3Witness * tau0 6` belongs to the repaired union `ncBipartiteKleinPairing 1 3`. -/
theorem erratum3Witness_mul_tau0_mem_ncBipartiteKleinPairing :
    erratum3Witness * tau0 6 ∈ ncBipartiteKleinPairing 1 3 :=
  mul_tau0_mem_ncBipartiteKleinPairing erratum3Witness_mem_bipartiteNonorientableRibbonGraphs

private def fin6Rem4 (a : Fin 5) (i : Fin 4) : Fin 6 :=
  (0 : Fin 6).succAbove (a.succAbove i)

private def fin6Matching (p : Fin 5 × Fin 3) : Equiv.Perm (Fin 6) :=
  let p0 := p.1.succ
  let rem4 := fin6Rem4 p.1
  let q0 := rem4 0
  let q1 := rem4 p.2.succ
  let r0 := rem4 ((0 : Fin 4).succAbove (p.2.succAbove 0))
  let r1 := rem4 ((0 : Fin 4).succAbove (p.2.succAbove 1))
  Equiv.swap 0 p0 * Equiv.swap q0 q1 * Equiv.swap r0 r1

private def fin6BipPerm (p : Fin 5 × Fin 3) : Equiv.Perm (Fin 6 × Bool) :=
  let σ := fin6Matching p
  { toFun := fun x ↦ (σ x.1, x.2 == (decide (Even x.1.1) == decide (Even (σ x.1).1)))
    invFun := fun x ↦ (σ x.1, x.2 == (decide (Even x.1.1) == decide (Even (σ x.1).1)))
    left_inv := fun x ↦ by
      have hinv : ∀ q : Fin 5 × Fin 3, ∀ i : Fin 6, fin6Matching q (fin6Matching q i) = i := by
        decide
      have hσ : σ (σ x.1) = x.1 := hinv p x.1
      rcases x with ⟨i, (_ | _)⟩ <;> simp only [Prod.mk.injEq, hσ, true_and] <;>
        cases decide (Even i.1) <;> cases decide (Even (σ i).1) <;> rfl
    right_inv := fun x ↦ by
      have hinv : ∀ q : Fin 5 × Fin 3, ∀ i : Fin 6, fin6Matching q (fin6Matching q i) = i := by
        decide
      have hσ : σ (σ x.1) = x.1 := hinv p x.1
      rcases x with ⟨i, (_ | _)⟩ <;> simp only [Prod.mk.injEq, hσ, true_and] <;>
        cases decide (Even i.1) <;> cases decide (Even (σ i).1) <;> rfl }

private theorem fin6BipPerm_injective : Function.Injective fin6BipPerm := by
  have hfin : ∀ p₁ p₂ : Fin 5 × Fin 3, fin6Matching p₁ = fin6Matching p₂ → p₁ = p₂ := by decide
  intro p₁ p₂ heq
  apply hfin
  ext1 i
  exact congrArg Prod.fst (DFunLike.congr_fun heq (i, true))

private theorem fin6Rem4_surj :
    ∀ (a : Fin 5) (x : Fin 6), x ≠ 0 → x ≠ a.succ → ∃ i : Fin 4, fin6Rem4 a i = x := by
  decide

private theorem fin6Matching_hit (σ : Fin 6 → Fin 6) (hinv : ∀ i, σ (σ i) = i)
    (hne : ∀ i, σ i ≠ i) : ∃ p : Fin 5 × Fin 3, ∀ i, fin6Matching p i = σ i := by
  have h0_ne : σ 0 ≠ 0 := hne 0
  let a : Fin 5 := ⟨(σ 0).1 - 1, by have := (σ 0).isLt; have := Fin.val_ne_of_ne h0_ne; omega⟩
  have ha : a.succ = σ 0 := Fin.ext (by simp [a]; have := Fin.val_ne_of_ne h0_ne; omega)
  let q0 := fin6Rem4 a 0
  have hq0_ne0 : q0 ≠ 0 := by
    have h : ∀ a' : Fin 5, fin6Rem4 a' 0 ≠ 0 := by decide
    exact h a
  have hq0_nea : q0 ≠ a.succ := by
    have h : ∀ a' : Fin 5, fin6Rem4 a' 0 ≠ a'.succ := by decide
    exact h a
  have hσq0_ne0 : σ q0 ≠ 0 := fun h ↦ hq0_nea (by
    have h2 : σ (σ q0) = σ 0 := congrArg σ h
    rw [hinv q0, ← ha] at h2
    exact h2)
  have hσq0_nea : σ q0 ≠ a.succ := fun h ↦ hq0_ne0 (by
    have h2 : σ (σ q0) = σ a.succ := congrArg σ h
    rw [hinv q0, ha, hinv 0] at h2
    exact h2)
  obtain ⟨i, hi⟩ := fin6Rem4_surj a (σ q0) hσq0_ne0 hσq0_nea
  have hi_ne0 : i ≠ 0 := fun h ↦ by subst h; exact hne q0 hi.symm
  let b : Fin 3 := ⟨i.1 - 1, by have := i.isLt; have := Fin.val_ne_of_ne hi_ne0; omega⟩
  have hb : b.succ = i := Fin.ext (by simp [b]; have := Fin.val_ne_of_ne hi_ne0; omega)
  refine ⟨(a, b), fun x ↦ ?_⟩
  have hcover : ∀ a' : Fin 5, ∀ b' : Fin 3, ∀ y : Fin 6,
      y = 0 ∨ y = a'.succ ∨ y = fin6Rem4 a' 0 ∨ y = fin6Rem4 a' b'.succ ∨
        y = fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 0)) ∨
        y = fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 1)) := by decide
  have hdisj : ∀ a' : Fin 5, ∀ b' : Fin 3,
      let r0 := fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 0))
      let r1 := fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 1))
      r0 ≠ 0 ∧ r0 ≠ a'.succ ∧ r0 ≠ fin6Rem4 a' 0 ∧ r0 ≠ fin6Rem4 a' b'.succ := by decide
  have hm0 : ∀ a' : Fin 5, ∀ b' : Fin 3, fin6Matching (a', b') 0 = a'.succ := by decide
  have hma : ∀ a' : Fin 5, ∀ b' : Fin 3, fin6Matching (a', b') a'.succ = 0 := by decide
  have hmq0 : ∀ a' : Fin 5, ∀ b' : Fin 3,
      fin6Matching (a', b') (fin6Rem4 a' 0) = fin6Rem4 a' b'.succ := by decide
  have hmq1 : ∀ a' : Fin 5, ∀ b' : Fin 3,
      fin6Matching (a', b') (fin6Rem4 a' b'.succ) = fin6Rem4 a' 0 := by decide
  have hmr0 : ∀ a' : Fin 5, ∀ b' : Fin 3,
      fin6Matching (a', b') (fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 0))) =
        fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 1)) := by decide
  have hmr1 : ∀ a' : Fin 5, ∀ b' : Fin 3,
      fin6Matching (a', b') (fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 1))) =
        fin6Rem4 a' ((0 : Fin 4).succAbove (b'.succAbove 0)) := by decide
  let r0 := fin6Rem4 a ((0 : Fin 4).succAbove (b.succAbove 0))
  let r1 := fin6Rem4 a ((0 : Fin 4).succAbove (b.succAbove 1))
  obtain ⟨hr0_0, hr0_a, hr0_q0, hr0_q1⟩ := hdisj a b
  have hσq0 : σ q0 = fin6Rem4 a b.succ := by rw [hb, hi]
  have hσr0 : σ r0 = r1 := by
    have hσ_inj : Function.Injective σ := fun u v huv ↦ by
      have := congrArg σ huv; rwa [hinv u, hinv v] at this
    rcases hcover a b (σ r0) with h | h | h | h | h | h
    · exact absurd (hσ_inj (h.trans (by rw [ha, hinv 0]))) hr0_a
    · exact absurd (hσ_inj (h.trans ha)) hr0_0
    · exact absurd (hσ_inj (h.trans (by rw [← hσq0, hinv]))) hr0_q1
    · exact absurd (hσ_inj (h.trans hσq0.symm)) hr0_q0
    · exact absurd h (hne r0)
    · exact h
  rcases hcover a b x with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hm0, ha]
  · rw [hma, ha, hinv]
  · rw [hmq0, hσq0]
  · rw [hmq1, ← hσq0, hinv]
  · rw [hmr0]; exact hσr0.symm
  · rw [hmr1]; change r0 = σ r1; rw [← hσr0, hinv]

private theorem exists_fin6BipPerm_of_mem {k p : ℕ} {τ₁ : Equiv.Perm (Fin 6 × Bool)}
    (hτ₁ : τ₁ ∈ bipartiteNonorientableRibbonGraphs k p 3) :
    ∃ q : Fin 5 × Fin 3, fin6BipPerm q = τ₁ := by
  obtain ⟨hG, hB, _⟩ := mem_bipartiteNonorientableRibbonGraphs_iff.1 hτ₁
  obtain ⟨hpm, hcomm, _, _, _⟩ := mem_nonorientableRibbonGraphs_iff.1 hG
  have hBiff := isPosBlack_perm_iff_of_black hB
  let σ : Fin 6 → Fin 6 := fun i ↦ (τ₁ (i, true)).1
  have hfst : ∀ x : Fin 6 × Bool, (τ₁ x).1 = σ x.1 := fun x ↦ by
    rcases x with ⟨i, (_ | _)⟩
    · have h := congrArg Prod.fst (DFunLike.congr_fun hcomm (i, true))
      simpa [Equiv.Perm.mul_apply, σ] using h.symm
    · rfl
  have hinv : ∀ i : Fin 6, σ (σ i) = i := fun i ↦ by
    have h := congrArg Prod.fst (hpm.apply_apply (i, true))
    change (τ₁ (τ₁ (i, true))).1 = i at h
    rw [hfst (τ₁ (i, true)), hfst (i, true)] at h
    exact h
  have hne : ∀ i : Fin 6, σ i ≠ i := fun i hi ↦ by
    rcases hx : τ₁ (i, true) with ⟨j, (_ | _)⟩
    · have hj : j = i := by simpa [σ, hx] using hi
      rw [hj] at hx
      have hb := hBiff (i, true)
      rw [hx] at hb
      simp only [isPosBlack_iff] at hb
      cases he : decide (Even i.1) <;> simp_all
    · have hj : j = i := by simpa [σ, hx] using hi
      rw [hj] at hx; exact hpm.apply_ne (i, true) hx
  obtain ⟨q, hq⟩ := fin6Matching_hit σ hinv hne
  refine ⟨q, ?_⟩
  have hcomm_fn : ∀ i : Fin 6, τ₁ (i, false) = tau0 6 (τ₁ (i, true)) := fun i ↦ by
    have h := DFunLike.congr_fun hcomm (i, true)
    simpa [Equiv.Perm.mul_apply] using h.symm
  have hsnd : ∀ i : Fin 6,
      (τ₁ (i, true)).2 = (decide (Even i.1) == decide (Even (σ i).1)) := fun i ↦ by
    have h := hBiff (i, decide (Even i.1))
    have hbl : isPosBlack 3 (i, decide (Even i.1)) := by simp
    have hb2 := h.2 hbl
    cases he : decide (Even i.1)
    · rw [he] at hb2
      rw [hcomm_fn i, tau0_apply, isPosBlack_iff] at hb2
      simp only [Bool.false_beq]
      rw [← hfst (i, true)]
      cases h2 : (τ₁ (i, true)).2 <;> simp_all
    · rw [he] at hb2
      rw [isPosBlack_iff] at hb2
      simp only [Bool.true_beq]
      rw [← hfst (i, true)]
      exact hb2
  ext1 x
  rcases x with ⟨i, b⟩
  cases b
  · rw [hcomm_fn i]
    refine Prod.ext ?_ ?_
    · change fin6Matching q i = (tau0 6 (τ₁ (i, true))).1
      rw [hq i, tau0_apply]
    · change (false == (decide (Even i.1) == decide (Even (fin6Matching q i).1))) =
        (tau0 6 (τ₁ (i, true))).2
      rw [hq i, tau0_apply, hsnd i]
      cases decide (Even i.1) <;> cases decide (Even (σ i).1) <;> rfl
  · refine Prod.ext ?_ ?_
    · change fin6Matching q i = (τ₁ (i, true)).1
      rw [hq i]
    · change (true == (decide (Even i.1) == decide (Even (fin6Matching q i).1))) = (τ₁ (i, true)).2
      rw [hq i, hsnd i]
      cases decide (Even i.1) <;> cases decide (Even (σ i).1) <;> rfl

/-- Exact enumeration at `n = 3, p = 1`: `|b̃_{2,1}(3)| = 3`. -/
theorem card_bipartiteNonorientableRibbonGraphs_two_three :
    Fintype.card (bipartiteNonorientableRibbonGraphs 2 1 3) = 3 := by
  let S : Set (Fin 5 × Fin 3) :=
    {q | (fin6BipPerm q : Equiv.Perm (Fin (2 * 3) × Bool)) ∈
      bipartiteNonorientableRibbonGraphs 2 1 3}
  let _ : DecidablePred (· ∈ S) := fun q ↦ by
    let w : Equiv.Perm (Fin (2 * 3) × Bool) := fin6BipPerm q
    exact inferInstanceAs (Decidable (w ∈ bipartiteNonorientableRibbonGraphs 2 1 3))
  let e : S ≃ bipartiteNonorientableRibbonGraphs 2 1 3 :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨fin6BipPerm q, hq⟩
      invFun := fun ⟨τ₁, hτ₁⟩ ↦
        ⟨Classical.choose (exists_fin6BipPerm_of_mem hτ₁), by
          dsimp only [S, Set.mem_ofPred_eq]
          rw [Classical.choose_spec (exists_fin6BipPerm_of_mem hτ₁)]
          exact hτ₁⟩
      left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (by
        apply fin6BipPerm_injective
        exact Classical.choose_spec (exists_fin6BipPerm_of_mem hq))
      right_inv := fun ⟨τ₁, hτ₁⟩ ↦
        Subtype.ext (Classical.choose_spec (exists_fin6BipPerm_of_mem hτ₁)) }
  rw [← Fintype.card_congr e]
  have hdec : Fintype.card S = 3 := by decide
  exact hdec

/-- Exact enumeration of the literal strict-upper-bound union at `n = 3, p = 1`:
`|ncBipartiteKleinPairingLiteral 1 3| = 2`. -/
theorem card_ncBipartiteKleinPairingLiteral_one_three :
    Fintype.card (ncBipartiteKleinPairingLiteral 1 3) = 2 := by
  let litCond : Equiv.Perm (Fin (2 * 3) × Bool) → Prop := fun τ₁ ↦
    τ₁ ∈ bipartiteNonorientableRibbonGraphs 2 1 3 ∧
      ∃ u v : Fin 6, u < v ∧ (v : ℕ) + 1 < 6 ∧
        (τ₁ * tau0 6) (u, true) = (v, false) ∧
        ∀ a : Fin 6, a < u → ((τ₁ * tau0 6) (a, true)).2 = true
  let S : Set (Fin 5 × Fin 3) := {q | litCond (fin6BipPerm q)}
  let _ : DecidablePred (· ∈ S) := fun q ↦ by
    let w : Equiv.Perm (Fin (2 * 3) × Bool) := fin6BipPerm q
    exact inferInstanceAs (Decidable (w ∈ bipartiteNonorientableRibbonGraphs 2 1 3 ∧
      ∃ u v : Fin 6, u < v ∧ (v : ℕ) + 1 < 6 ∧
        (fin6BipPerm q * tau0 6) (u, true) = (v, false) ∧
        ∀ a : Fin 6, a < u → ((fin6BipPerm q * tau0 6) (a, true)).2 = true))
  have hlit_iff : ∀ τ₁ : Equiv.Perm (Fin (2 * 3) × Bool),
      litCond τ₁ ↔ τ₁ * tau0 6 ∈ ncBipartiteKleinPairingLiteral 1 3 := fun τ₁ ↦ by
    constructor
    · rintro ⟨hτ₁, u, v, huv, hv, hπu, hbelow⟩
      obtain ⟨u₀, v₀, huv₀, hev₀, hbip₀⟩ :=
        mem_ncBipartiteKleinPairing_iff.1 (mul_tau0_mem_ncBipartiteKleinPairing hτ₁)
      have hslice₀ := (mem_ncBipartiteKleinPairingSlice_iff.1 hbip₀).1
      obtain ⟨_, hπu₀, hbelow₀⟩ := mem_ncKleinPairingSlice_iff.1 hslice₀
      have hu : u = u₀ := by
        rcases lt_trichotomy u u₀ with hlt | rfl | hgt
        · have h := hbelow₀ u hlt; rw [hπu] at h; simp at h
        · rfl
        · have h := hbelow u₀ hgt; rw [hπu₀] at h; simp at h
      subst hu
      have hv_eq : v = v₀ := congrArg Prod.fst (hπu.symm.trans hπu₀)
      subst hv_eq
      exact mem_ncBipartiteKleinPairingLiteral_iff.2 ⟨u, v, huv₀, hv, hev₀, hbip₀⟩
    · intro hπ
      obtain ⟨u, v, huv, hv, hev, hbip⟩ := mem_ncBipartiteKleinPairingLiteral_iff.1 hπ
      have hτ₁ := mul_tau0_mem_bipartiteNonorientableRibbonGraphs_two
        (mem_ncBipartiteKleinPairing_iff.2 ⟨u, v, huv, hev, hbip⟩)
      obtain ⟨_, hπu, hbelow⟩ := mem_ncKleinPairingSlice_iff.1
        (mem_ncBipartiteKleinPairingSlice_iff.1 hbip).1
      have hmul : (τ₁ * tau0 6) * tau0 6 = τ₁ := by
        rw [mul_assoc, tau0_mul_self, mul_one]
      refine ⟨?_, u, v, huv, hv, ?_, ?_⟩
      · simpa [hmul] using hτ₁
      · simpa [hmul] using hπu
      · simpa [hmul] using hbelow
  let e : S ≃ ncBipartiteKleinPairingLiteral 1 3 :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨fin6BipPerm q * tau0 6, (hlit_iff (fin6BipPerm q)).1 hq⟩
      invFun := fun ⟨π, hπ⟩ ↦
        let hτ₁ : π * tau0 6 ∈ bipartiteNonorientableRibbonGraphs 2 1 3 :=
          ((hlit_iff (π * tau0 6)).2 (by simpa [mul_assoc] using hπ)).1
        let q := Classical.choose (exists_fin6BipPerm_of_mem hτ₁)
        let hq : fin6BipPerm q = π * tau0 6 :=
          Classical.choose_spec (exists_fin6BipPerm_of_mem hτ₁)
        ⟨q, (hlit_iff (fin6BipPerm q)).2 (by
          rw [hq]; simpa [mul_assoc] using hπ)⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext
        apply fin6BipPerm_injective
        let π : Equiv.Perm (Fin (2 * 3) × Bool) := fin6BipPerm q * tau0 6
        have hπ : π ∈ ncBipartiteKleinPairingLiteral 1 3 := (hlit_iff (fin6BipPerm q)).1 hq
        have hτ₁ : π * tau0 6 ∈ bipartiteNonorientableRibbonGraphs 2 1 3 :=
          ((hlit_iff (π * tau0 6)).2 (by simpa [mul_assoc] using hπ)).1
        have hspec := Classical.choose_spec (exists_fin6BipPerm_of_mem hτ₁)
        have hcancel : π * tau0 6 = fin6BipPerm q := by
          dsimp only [π]; rw [mul_assoc, tau0_mul_self, mul_one]
        exact hspec.trans hcancel
      right_inv := fun ⟨π, hπ⟩ ↦ by
        apply Subtype.ext
        have hτ₁ : π * tau0 6 ∈ bipartiteNonorientableRibbonGraphs 2 1 3 :=
          ((hlit_iff (π * tau0 6)).2 (by simpa [mul_assoc] using hπ)).1
        have hspec := Classical.choose_spec (exists_fin6BipPerm_of_mem hτ₁)
        change (fin6BipPerm (Classical.choose (exists_fin6BipPerm_of_mem hτ₁)) :
            Equiv.Perm (Fin (2 * 3) × Bool)) * tau0 6 = π
        rw [hspec, mul_assoc, tau0_mul_self, mul_one] }
  rw [← Fintype.card_congr e]
  have hdec : Fintype.card S = 2 := by decide
  exact hdec

/-- `ncBipartiteKleinPairingLiteral 1 3` has strictly fewer elements (`2 < 3`) than
`bipartiteNonorientableRibbonGraphs 2 1 3` (`b̃_{2,1}(3)`). -/
theorem card_bipartiteNonorientableRibbonGraphs_two_three_gt_literal :
    Fintype.card (ncBipartiteKleinPairingLiteral 1 3) <
      Fintype.card (bipartiteNonorientableRibbonGraphs 2 1 3) := by
  rw [card_bipartiteNonorientableRibbonGraphs_two]
  refine Set.card_lt_card ⟨fun π hπ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨u, v, huv, _, hev, hsl⟩ := mem_ncBipartiteKleinPairingLiteral_iff.1 hπ
    exact mem_ncBipartiteKleinPairing_iff.2 ⟨u, v, huv, hev, hsl⟩
  · exact erratum3Witness_mul_tau0_notMem_ncBipartiteKleinPairingLiteral
      (hsub erratum3Witness_mul_tau0_mem_ncBipartiteKleinPairing)

/-- **Figure 11(a)**: bipartite toroidal ribbon graph / annular pairing `(1, 4)(2, 5)(3, 6)` on
`Fin 6` (0-based `(0, 3)(1, 4)(2, 5)`). -/
@[expose] def fig11aPairing : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- `fig11aPairing` belongs to `bipartiteOrientableRibbonGraphs 1 1 3` (`ã_{1,1}(3)`). -/
theorem fig11aPairing_mem_bipartiteOrientableRibbonGraphs :
    fig11aPairing ∈ bipartiteOrientableRibbonGraphs 1 1 3 := by
  let w : Equiv.Perm (Fin (2 * 3)) := fig11aPairing
  change w ∈ bipartiteOrientableRibbonGraphs 1 1 3
  decide

/-- `fig11aPairing` belongs to `ncBipartiteTorusPairingSlice 1 3 0 3`
(`NC̃_{2,1,4}^{T,1}(6)` in 1-based indexing). -/
theorem fig11aPairing_mem_ncBipartiteTorusPairingSlice :
    fig11aPairing ∈ ncBipartiteTorusPairingSlice 1 3 0 3 := by
  let w : Equiv.Perm (Fin (2 * 3)) := fig11aPairing
  change w ∈ ncBipartiteTorusPairingSlice 1 3 0 3
  decide

/-- `fig11aPairing` belongs to `ncBipartiteTorusPairing 1 3` (`NC̃_2^{T,1}(6)`). -/
theorem fig11aPairing_mem_ncBipartiteTorusPairing :
    fig11aPairing ∈ ncBipartiteTorusPairing 1 3 :=
  (bipartiteOrientableRibbonGraphs_one_eq_ncBipartiteTorusPairing 1 3) ▸
    fig11aPairing_mem_bipartiteOrientableRibbonGraphs

/-- **Figure 11(b)**: `fig7Tau1 = (1, 5)(-1, -5)(2, 6)(-2, -6)(3, -4)(-3, 4)` belongs to
`bipartiteNonorientableRibbonGraphs 1 2 3` (`b̃_{1,2}(3)`). -/
theorem fig7Tau1_mem_bipartiteNonorientableRibbonGraphs :
    fig7Tau1 ∈ bipartiteNonorientableRibbonGraphs 1 2 3 := by
  let w : Equiv.Perm (Fin (2 * 3) × Bool) := fig7Tau1
  change w ∈ bipartiteNonorientableRibbonGraphs 1 2 3
  decide

/-- **Figure 11(b)**: `fig7Tau1 * tau0 6` belongs to `ncBipartiteSymAnnular 2 3`
(`NC̃_2^{δ,2}(6, -6)`). -/
theorem fig7Tau1_mul_tau0_mem_ncBipartiteSymAnnular :
    fig7Tau1 * tau0 6 ∈ ncBipartiteSymAnnular 2 3 :=
  mul_tau0_mem_ncBipartiteSymAnnular fig7Tau1_mem_bipartiteNonorientableRibbonGraphs

end Witnesses

end Papers.arxiv_2510_22308
