module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PhiZero

/-!
# Construction, Termination, and Weight Preservation of $\Phi$

Formalizes Sections 4.1–4.3 (up to `prop:Phi weights`) of Dennin (`arXiv:2508.11879`): the
northwest convergence region $\Sigma_{*,k}(D, p)$ (`sigmaRegion`), the step operator `phiStep`
(together with the literal definition `phiStepLiteral` from `4_delta_bijection.tex:253`; see
`DeltaWitnesses.lean` for `phiStepLiteral_counterexample`), `prop:phi props`, termination
`cor:phi terminates`, the maps `phiA`, `phiB`, `phiMap` (`def:Phi_A/B`), and weight preservation
`prop:Phi weights`.

## Main declarations

- `sigmaRegion`, `mem_sigmaRegion_iff`.
- `phiStepLiteral` (literal statement from `4_delta_bijection.tex:253`).
- `phiStep`, `phiStep_props` (`prop:phi props`).
- `phiSeq`, `phiSeq_terminates` (`cor:phi terminates`), `phiTermIdx`, `phiEnd`.
- `phiA`, `phiB`, `phiMap`, `phiMap_mem_coversTarget`.
- `phiMap_rowWeight`, `phiMap_paddedWeight_eq`, `phiMap_paddedWeight_div_eq` (`prop:Phi weights`).

## Source correspondence

Corresponds to `4_delta_bijection.tex` (§4.1 `def:Phi_A/B`, §4.2
`prop:phi props`, `cor:phi terminates`, and §4.3 `prop:Phi weights`).

## Formalization Notes

- At `4_delta_bijection.tex:253`, the displayed condition for `φ_{*,k}(P, p)` to branch to
  `swap(slide(P, p))` asks that `slide(P, p)` be both `(*, k)`-aligned and swappable. On
  Figure `fig:Phi_A`'s `(P₀, p₀)` (`slide(P₀, p₀) = (P₀, (1, 3))`), `slide(P₀, p₀)` is swappable
  with `swap(slide(P₀, p₀)) = (P₁, p₁)` `(.A, k)`-aligned, whereas `(P₀, (1, 3))` itself fails
  `(.A, k)`-alignment (`phiStepLiteral_counterexample`). The sharp condition used in the paper's
  proofs (`4_delta_bijection.tex:644`, `4_delta_bijection.tex:968`) requires `slide(P, p)` to be
  swappable and `swap(slide(P, p))` to be `(*, k)`-aligned (`phiStep`).
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_apply_inv_self₆ (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_inv_apply_self₆ (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

section SigmaAndStep

/-- The finite region `Σ_{*,k}(D, p)` of coordinates `(r, c)` lying weakly northwest of both
pipes `westPipe D p.1 p.2` and `k`, additionally restricted to rows `< λ^t_{π w⁻¹(k)}` when
`kind = .B` (`4_delta_bijection.tex:474-484`). -/
noncomputable def sigmaRegion {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  @Finset.filter _
    (fun x : ℕ × ℕ ↦
      IsNorthwestOfPipe D (westPipe D p.1 p.2) x ∧
      IsNorthwestOfPipe D k x ∧
      match kind with
      | .A => True
      | .B =>
        x.1 < lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))
    (fun _ ↦ Classical.propDecidable _)
    (Finset.range (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k + 1) ×ˢ Finset.range (k + 1))

theorem mem_sigmaRegion_iff {n : ℕ} {π : SymmInf} {kind : PairKind} {k : ℕ} {D : PipeDream n}
    {p x : ℕ × ℕ} :
    x ∈ sigmaRegion π kind k D p ↔
      IsNorthwestOfPipe D (westPipe D p.1 p.2) x ∧
      IsNorthwestOfPipe D k x ∧
      match kind with
      | .A => True
      | .B => x.1 < lehmerCode π⁻¹
          ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := by
  classical
  simp only [sigmaRegion, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    have hnw_k := (isNorthwestOfPipe_iff D k x).mp h.2.1
    refine ⟨⟨Nat.lt_succ_of_le hnw_k.1, Nat.lt_succ_of_le ?_⟩, h⟩
    have hant := enterCol_antitone D (Nat.zero_le x.1) hnw_k.1
    rw [enterCol_zero] at hant
    exact hnw_k.2.trans hant

/-- Literal step operator from `4_delta_bijection.tex:250-256`, which checks whether
`slide(D, p)` is `(kind, k)`-aligned (refuted by `phiStepLiteral_counterexample`). -/
noncomputable def phiStepLiteral {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n × (ℕ × ℕ) :=
  let p' := slidePos D p
  @ite _ (IsSwappable D p' ∧ IsAligned π kind k D p') (Classical.propDecidable _)
    (swapPD D p', swapTarget D p') (D, p')

theorem phiStepLiteral_def {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) :
    phiStepLiteral π kind k D p =
      let p' := slidePos D p
      @ite _ (IsSwappable D p' ∧ IsAligned π kind k D p') (Classical.propDecidable _)
        (swapPD D p', swapTarget D p') (D, p') := by
  rw [phiStepLiteral]

/-- Sharp repaired step operator `φ_{*,k}(D, p)` (`4_delta_bijection.tex:253`, matching the
proofs at `4_delta_bijection.tex:644` and `4_delta_bijection.tex:968`): swaps when `slide(D, p)` is
swappable and `swap(slide(D, p))` is `(kind, k)`-aligned. -/
noncomputable def phiStep {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n × (ℕ × ℕ) :=
  let p' := slidePos D p
  @ite _ (IsSwappable D p' ∧ IsAligned π kind k (swapPD D p') (swapTarget D p'))
    (Classical.propDecidable _)
    (swapPD D p', swapTarget D p') (D, p')

theorem phiStep_def {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) :
    phiStep π kind k D p =
      let p' := slidePos D p
      @ite _ (IsSwappable D p' ∧ IsAligned π kind k (swapPD D p') (swapTarget D p'))
        (Classical.propDecidable _)
        (swapPD D p', swapTarget D p') (D, p') := by
  rw [phiStep]

theorem isAligned_lt_upper {n k : ℕ} {π : SymmInf} (hπn : π ∈ symmSubgroup n) {kind : PairKind}
    {D : PipeDream n} {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    k < n ∧ p.1 + p.2 + 1 < n := by
  have hal' := (isAligned_def π kind k D p).mp hal
  have hk : k < n := by
    rcases hal' with ⟨_, _, hcond⟩
    cases kind with
    | A =>
      have hab : westPipe D p.1 p.2 < k := (mem_inversionFinset_iff.mp hcond).1
      have hinv : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k <
          ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) :=
        (mem_inversionFinset_iff.mp hcond).2
      by_contra! hkn
      have hk_fix : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k = k :=
        (inv_mem D.wirePerm_mem_symmSubgroup) k hkn
      have ha_fix : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) < n := by
        by_cases ha : westPipe D p.1 p.2 < n
        · exact apply_lt_of_mem_symmSubgroup (inv_mem D.wirePerm_mem_symmSubgroup) ha
        · rw [(inv_mem D.wirePerm_mem_symmSubgroup) _ (not_lt.mp ha)] at hinv; omega
      omega
    | B =>
      by_contra! hkn
      have hk_fix : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k = k :=
        (inv_mem D.wirePerm_mem_symmSubgroup) k hkn
      have hpk : (π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) = k := by
        rw [hk_fix, hπn k hkn]
      have h0 : lehmerCode π⁻¹ k = 0 := lehmerCode_eq_zero_of_mem_symmSubgroup (inv_mem hπn) hkn
      have hlt := hcond.2
      rw [hpk, h0] at hlt
      omega
  have hnw_strict := isNorthwestOfPipe_lt_inv_of_bump hal'.1 hal'.2.1 (isAligned_lt_pipe hal).ne
  have hent_lt : p.1 + enterCol D k p.1 < n := by
    by_contra! hge
    have hn1 := northPipe_enterCol hnw_strict.1.le
    rw [northPipe_of_ge D hge] at hn1
    omega
  exact ⟨hk, by have := hnw_strict.2.1; omega⟩

theorem enterCol_lt_enterCol_of_nw_bump {n k : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hbump : ¬ isCross D p) (hnw : IsNorthwestOfPipe D k p)
    (hlt : westPipe D p.1 p.2 < k) :
    ∀ r ≤ p.1, enterCol D (westPipe D p.1 p.2) r < enterCol D k r := by
  set b := westPipe D p.1 p.2
  have hbp := enterCol_lt_of_bump hbump
  have hnw' := isNorthwestOfPipe_lt_inv_of_bump hbump hnw hlt.ne
  have hp_lt : enterCol D b p.1 < enterCol D k p.1 := by
    have h1 : p.2 = enterCol D b p.1 := hbp.2.2.1
    have h2 : p.2 < enterCol D k p.1 := hnw'.2.1
    omega
  by_cases hinv : (b, k) ∈ inversionFinset D.wirePerm⁻¹
  · have hsp := crossingPos_spec_of_lt hred hlt hinv
    have hle_q : p.1 ≤ (crossingPos D b k).1 := by
      by_contra! hgt
      have := hsp.2.2.2.2.2.2.2.2.2 p.1 hgt hnw'.1.le
      omega
    exact fun r hr ↦ hsp.2.2.2.2.2.2.2.2.1 r (hr.trans hle_q)
  · have hent := (enterCol_lt_of_not_inv_of_isReduced hred hlt hinv).2
    exact fun r hr ↦ hent r (hr.trans hbp.1)

private lemma not_isAligned_step_cross {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    let p' := slidePos D p
    IsSwappable D p' →
    ¬ IsAligned π kind k (swapPD D p') (swapTarget D p') →
    westPipe D p'.1 p'.2 < westPipe D p.1 p.2 := by
  intro p' hsw hnot
  have hal' := (isAligned_def π kind k D p).mp hal
  set a := westPipe D p'.1 p'.2
  set b := westPipe D p.1 p.2
  have hsl := isAligned_isSlidable hπ hal
  have hbp := enterCol_lt_of_bump (not_isCross_slidePos hsl)
  have hsb : southPipe D p'.1 p'.2 = b := southPipe_slidePos hsl
  have hne : a ≠ b := hsb ▸ westPipe_ne_southPipe D p'.1 p'.2
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact hab
  · exfalso
    apply hnot
    set Q := swapPD D p'
    set q := swapTarget D p'
    have hsp := swapPD_spec hred hsw
    have hqb : westPipe Q q.1 q.2 = b := hsp.2.2.2.2.2.1.trans hsb
    have hq_cross : isCross D q := hsp.2.1
    have hord := hsp.2.2.2.2.2.2.2
    have hq_lt_p : q.1 < p.1 := by
      rcases hord with ⟨hab, _⟩ | ⟨_, hqpr, _⟩
      · rw [hsb] at hab; omega
      · rwa [slidePos_fst] at hqpr
    have hbk : b < k := isAligned_lt_pipe hal
    have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal'.1 hal'.2.1 hbk
    have hak : a ≠ k := by
      intro heq
      subst heq
      have hinv_bk : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := (isSwappable_def D p').mp hsw |>.2
        rwa [hsb, min_eq_right hba.le, max_eq_left hba.le] at this
      have hsp_bk := crossingPos_spec_of_lt hred hba hinv_bk
      have hq_eq : q = crossingPos D b a :=
        (swapTarget_def D p').trans (by rw [hsb, crossingPos_symm])
      rw [← hq_eq] at hsp_bk
      have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal'.1 hal'.2.1 hbk.ne
      have h1 : enterCol D a p.1 < enterCol D (westPipe D p.1 p.2) p.1 :=
        hsp_bk.2.2.2.2.2.2.2.2.2 p.1 hq_lt_p hnw'.1.le
      have h2 : enterCol D (westPipe D p.1 p.2) p.1 < enterCol D a p.1 := hlt_col p.1 le_rfl
      omega
    have hnw_q : IsNorthwestOfPipe Q k q := by
      rw [isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.symm (hsb ▸ hbk.ne).symm,
        isNorthwestOfPipe_iff]
      have hinv_ba : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := (isSwappable_def D p').mp hsw |>.2
        rwa [hsb, min_eq_right hba.le, max_eq_left hba.le] at this
      have hsp_ba := crossingPos_spec_of_lt hred hba hinv_ba
      have hq_eq : q = crossingPos D b a :=
        (swapTarget_def D p').trans (by rw [hsb, crossingPos_symm])
      rw [← hq_eq] at hsp_ba
      refine ⟨hq_lt_p.le.trans ((isNorthwestOfPipe_iff D k p).mp hal'.2.1).1, ?_⟩
      rw [hsp_ba.2.2.2.1]
      exact (hlt_col q.1 hq_lt_p.le).le
    refine (isAligned_def π kind k Q q).mpr ⟨not_isCross_swapTarget_swapPD hred hsw, hnw_q, ?_⟩
    cases kind with
    | A =>
      rw [hqb, hsp.2.2.2.1]
      exact hal'.2.2
    | B =>
      rw [hqb, hsp.2.2.2.1]
      exact ⟨hal'.2.2.1, hq_lt_p.trans hal'.2.2.2⟩

private lemma phiStep_sigma_subset_of_slide {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p)
    (hnot : ¬ (IsSwappable D (slidePos D p) ∧
      IsAligned π kind k (swapPD D (slidePos D p)) (swapTarget D (slidePos D p)))) :
    sigmaRegion π kind k D (slidePos D p) ⊂ sigmaRegion π kind k D p := by
  have hal' := (isAligned_def π kind k D p).mp hal
  set p' := slidePos D p
  set a := westPipe D p'.1 p'.2
  set b := westPipe D p.1 p.2
  have hsl := isAligned_isSlidable hπ hal
  have hbp := enterCol_lt_of_bump (not_isCross_slidePos hsl)
  have hbp_p := enterCol_lt_of_bump hal'.1
  have hsb : southPipe D p'.1 p'.2 = b := southPipe_slidePos hsl
  have hab : a < b := by
    by_cases hsw : IsSwappable D p'
    · exact not_isAligned_step_cross hπ hred hal hsw (fun h ↦ hnot ⟨hsw, h⟩)
    · rcases lt_or_gt_of_ne (hsb ▸ westPipe_ne_southPipe D p'.1 p'.2) with h | h
      · exact h
      · exfalso; apply hsw
        exact (isSwappable_iff_order hred p').mpr ⟨not_isCross_slidePos hsl, Or.inl (hsb ▸ h)⟩
  have hbk : b < k := isAligned_lt_pipe hal
  have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal'.1 hal'.2.1 hbk
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_sigmaRegion_iff] at hx ⊢
    have hnw_x1 := (isNorthwestOfPipe_iff D a x).mp hx.1
    have hnw_xk := (isNorthwestOfPipe_iff D k x).mp hx.2.1
    refine ⟨?_, hx.2.1, hx.2.2⟩
    by_cases hinv_ab : (a, b) ∈ inversionFinset D.wirePerm⁻¹
    · have hsw : IsSwappable D p' := (isSwappable_def D p').mpr ⟨not_isCross_slidePos hsl,
        by rwa [hsb, min_eq_left hab.le, max_eq_right hab.le]⟩
      have hfail : ¬ IsAligned π kind k (swapPD D p') (swapTarget D p') := fun h ↦ hnot ⟨hsw, h⟩
      have hsp := swapPD_spec hred hsw
      set Q := swapPD D p'
      set q := swapTarget D p'
      have hq_lt : p.1 < q.1 := by
        rcases hsp.2.2.2.2.2.2.2 with ⟨_, hpqr, _⟩ | ⟨hba, _⟩
        · rwa [slidePos_fst] at hpqr
        · rw [hsb] at hba; omega
      have hsp_ab := crossingPos_spec_of_lt hred hab hinv_ab
      rw [← hsb, ← swapTarget_def D p'] at hsp_ab
      rw [hsb] at hsp_ab
      by_cases hxq : x.1 ≤ q.1
      · exact (isNorthwestOfPipe_iff D b x).mpr ⟨hxq.trans hsp_ab.2.2.1,
          hnw_x1.2.trans (hsp_ab.2.2.2.2.2.2.2.2.1 x.1 hxq).le⟩
      · have hqx : q.1 < x.1 := not_le.mp hxq
        have hak : a ≠ k := (hab.trans hbk).ne
        have hq_nw_fail : ¬ IsNorthwestOfPipe D k q := by
          intro hnw_k
          apply hfail
          refine (isAligned_def π kind k Q q).mpr ⟨not_isCross_swapTarget_swapPD hred hsw, ?_, ?_⟩
          · exact (isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.symm
              (hsb ▸ hbk.ne).symm q).mpr hnw_k
          · rw [hsp.2.2.2.2.2.1, hsb, hsp.2.2.2.1]
            cases kind with
            | A => exact hal'.2.2
            | B =>
              refine ⟨hal'.2.2.1, ?_⟩
              have hx_cut : x.1 < lehmerCode π⁻¹
                  ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := hx.2.2
              omega
        have hqk_ent : enterCol D k q.1 < enterCol D b q.1 := by
          have hq_le_k : q.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k :=
            lt_of_lt_of_le hqx hnw_xk.1
          have hq_not_col : ¬ q.2 ≤ enterCol D k q.1 := fun hc ↦
            hq_nw_fail ((isNorthwestOfPipe_iff D k q).mpr ⟨hq_le_k.le, hc⟩)
          have hq_ent_lt : enterCol D k q.1 < q.2 := not_le.mp hq_not_col
          rw [hsp_ab.2.2.2.1] at hq_ent_lt
          exact hq_ent_lt.trans (hsp_ab.2.2.2.2.2.2.2.2.1 q.1 le_rfl)
        have hinv_bk : (b, k) ∈ inversionFinset D.wirePerm⁻¹ := by
          by_contra hnot_bk
          have := (enterCol_lt_of_not_inv_of_isReduced hred hbk hnot_bk).2 q.1 hsp_ab.2.2.1
          omega
        have hsp_bk := crossingPos_spec_of_lt hred hbk hinv_bk
        have hq_bk_lt : (crossingPos D b k).1 < q.1 := by
          by_contra! hle
          have := hsp_bk.2.2.2.2.2.2.2.2.1 q.1 hle
          omega
        have hlt_x := hsp_bk.2.2.2.2.2.2.2.2.2 x.1 (hq_bk_lt.trans hqx) hnw_xk.1
        exact (isNorthwestOfPipe_iff D b x).mpr ⟨hnw_xk.1.trans hsp_bk.1.le,
          hnw_xk.2.trans hlt_x.le⟩
    · have hni := enterCol_lt_of_not_inv_of_isReduced hred hab hinv_ab
      exact (isNorthwestOfPipe_iff D b x).mpr ⟨hnw_x1.1.trans hni.1.le,
        hnw_x1.2.trans (hni.2 x.1 hnw_x1.1).le⟩
  · have hp_in : p ∈ sigmaRegion π kind k D p := by
      rw [mem_sigmaRegion_iff]
      refine ⟨(isNorthwestOfPipe_iff D b p).mpr ⟨hbp_p.1, hbp_p.2.2.1.le⟩, hal'.2.1, ?_⟩
      cases kind with
      | A => trivial
      | B => exact hal'.2.2.2
    rw [← heq, mem_sigmaRegion_iff] at hp_in
    have h1 : p.2 ≤ enterCol D a p.1 := ((isNorthwestOfPipe_iff D a p).mp hp_in.1).2
    have h2 : p'.2 = enterCol D a p.1 := by
      conv_rhs => rw [← slidePos_fst D p]
      exact hbp.2.2.1
    have h3 : p'.2 < p.2 := slidePos_snd_lt hsl
    omega

private lemma phiStep_sigma_subset_of_swap {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hal : IsAligned π kind k D p) (hsw : IsSwappable D (slidePos D p))
    (hal' : IsAligned π kind k (swapPD D (slidePos D p)) (swapTarget D (slidePos D p))) :
    sigmaRegion π kind k (swapPD D (slidePos D p)) (swapTarget D (slidePos D p)) ⊂
      sigmaRegion π kind k D p := by
  have hal_u := (isAligned_def π kind k D p).mp hal
  set p' := slidePos D p
  set Q := swapPD D p'
  set q := swapTarget D p'
  have hal'_u := (isAligned_def π kind k Q q).mp hal'
  set a := westPipe D p'.1 p'.2
  set b := westPipe D p.1 p.2
  have hsl := isAligned_isSlidable hπ hal
  have hsb : southPipe D p'.1 p'.2 = b := southPipe_slidePos hsl
  have hsp := swapPD_spec hred hsw
  have hqb : westPipe Q q.1 q.2 = b := hsp.2.2.2.2.2.1.trans hsb
  have hbk : b < k := isAligned_lt_pipe hal
  have hak : a ≠ k := by
    intro heq
    subst heq
    have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal_u.1 hal_u.2.1 hbk
    rcases hsp.2.2.2.2.2.2.2 with ⟨hab, _⟩ | ⟨hba, hqpr, _⟩
    · rw [hsb] at hab; omega
    · have hba' : b < a := hsb ▸ hba
      have hinv_ba : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := (isSwappable_def D p').mp hsw |>.2
        rwa [hsb, min_eq_right hba'.le, max_eq_left hba'.le] at this
      have hsp_ba := crossingPos_spec_of_lt hred hba' hinv_ba
      have hq_eq : q = crossingPos D b a :=
        (swapTarget_def D p').trans (by rw [hsb, crossingPos_symm])
      rw [← hq_eq] at hsp_ba
      have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal_u.1 hal_u.2.1 hbk.ne
      rw [slidePos_fst] at hqpr
      have h1 : enterCol D a p.1 < enterCol D (westPipe D p.1 p.2) p.1 :=
        hsp_ba.2.2.2.2.2.2.2.2.2 p.1 hqpr hnw'.1.le
      have h2 : enterCol D (westPipe D p.1 p.2) p.1 < enterCol D a p.1 := hlt_col p.1 le_rfl
      omega
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
  · rw [mem_sigmaRegion_iff] at hx ⊢
    rw [hqb, hsp.2.2.2.1] at hx
    have hx_nw1 := (isNorthwestOfPipe_iff Q b x).mp hx.1
    rw [hsp.2.2.2.1] at hx_nw1
    have hle_b : enterCol Q (southPipe D p'.1 p'.2) x.1 ≤ enterCol D (southPipe D p'.1 p'.2) x.1 :=
      enterCol_swapPD_b_le hred hsw (hsb ▸ hx_nw1.1)
    rw [hsb] at hle_b
    refine ⟨(isNorthwestOfPipe_iff D b x).mpr ⟨hx_nw1.1, hx_nw1.2.trans hle_b⟩,
      (isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.symm (hsb ▸ hbk.ne).symm x).mp hx.2.1, ?_⟩
    cases kind with
    | A => trivial
    | B => exact hx.2.2
  · have hne_ab := hsb ▸ westPipe_ne_southPipe D p'.1 p'.2
    rcases lt_or_gt_of_ne hne_ab with hab | hba
    · have hcon := enterCol_swapPD_b_lt_of_lt hred hsw (hsb ▸ hab)
      rw [hsb, slidePos_fst] at hcon
      have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal_u.1 hal_u.2.1 hbk.ne
      set x : ℕ × ℕ := (p.1 + 1, p'.2)
      have hx_in : x ∈ sigmaRegion π kind k D p := by
        rw [mem_sigmaRegion_iff]
        refine ⟨(isNorthwestOfPipe_iff D b x).mpr ⟨hcon.2.1, hcon.2.2.1.ge⟩,
          (isNorthwestOfPipe_iff D k x).mpr ⟨hnw'.1, ?_⟩, ?_⟩
        · rw [enterCol_succ D hnw'.1]
          exact (slidePos_snd_lt hsl).le.trans hnw'.2.2
        · cases kind with
          | A => trivial
          | B =>
            have hq_lt : p'.1 < q.1 := by
              rcases hsp.2.2.2.2.2.2.2 with ⟨_, hpqr, _⟩ | ⟨hba', _⟩
              · exact hpqr
              · rw [hsb] at hba'; omega
            rw [slidePos_fst] at hq_lt
            have hqb_cut := hal'_u.2.2.2
            rw [hsp.2.2.2.1] at hqb_cut
            dsimp only [x]
            omega
      rw [← heq, mem_sigmaRegion_iff] at hx_in
      have h1 := ((isNorthwestOfPipe_iff Q (westPipe Q q.1 q.2) x).mp hx_in.1).2
      rw [hqb] at h1
      change p'.2 ≤ enterCol (swapPD D p') b (p.1 + 1) at h1
      have h2 : enterCol (swapPD D p') b (p.1 + 1) < enterCol D b (p.1 + 1) := hcon.2.2.2
      have h3 : enterCol D b (p.1 + 1) = p'.2 := hcon.2.2.1
      omega
    · have hcon := enterCol_swapPD_b_lt_of_gt hred hsw (hsb ▸ hba)
      rw [hsb, slidePos_fst] at hcon
      have hbp_p := enterCol_lt_of_bump hal_u.1
      have hp_in : p ∈ sigmaRegion π kind k D p := by
        rw [mem_sigmaRegion_iff]
        refine ⟨(isNorthwestOfPipe_iff D b p).mpr ⟨hbp_p.1, hbp_p.2.2.1.le⟩, hal_u.2.1, ?_⟩
        cases kind with
        | A => trivial
        | B => exact hal_u.2.2.2
      rw [← heq, mem_sigmaRegion_iff] at hp_in
      have h1 := ((isNorthwestOfPipe_iff Q (westPipe Q q.1 q.2) p).mp hp_in.1).2
      rw [hqb] at h1
      change p.2 ≤ enterCol (swapPD D p') b p.1 at h1
      have h2 := hcon.2
      have h3 : p.2 = enterCol D b p.1 := hbp_p.2.2.1
      omega

private lemma phiStep_mem_partZero {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ} (hal : IsAligned π kind k D p)
    (hnot_al : ¬ IsAligned π kind k (phiStep π kind k D p).1 (phiStep π kind k D p).2) :
    phiStep π kind k D p ∈ partZero n π D.wirePerm := by
  have hal_u := (isAligned_def π kind k D p).mp hal
  set p' := slidePos D p
  have hbranch : ¬ (IsSwappable D p' ∧
      IsAligned π kind k (swapPD D p') (swapTarget D p')) := by
    rintro ⟨hsw, hal'⟩
    have heq : phiStep π kind k D p = (swapPD D p', swapTarget D p') := by
      rw [phiStep_def]; exact ite_eq_left ⟨hsw, hal'⟩
    rw [heq] at hnot_al
    exact hnot_al hal'
  have hstep : phiStep π kind k D p = (D, p') := by
    rw [phiStep_def]; exact ite_eq_right hbranch
  rw [hstep] at hnot_al ⊢
  have hsl := isAligned_isSlidable hπ hal
  have hsb : southPipe D p'.1 p'.2 = westPipe D p.1 p.2 := southPipe_slidePos hsl
  set a := westPipe D p'.1 p'.2
  set b := westPipe D p.1 p.2
  have hab : a < b := by
    by_cases hsw : IsSwappable D p'
    · exact not_isAligned_step_cross hπ hred hal hsw (fun h ↦ hbranch ⟨hsw, h⟩)
    · rcases lt_or_gt_of_ne (hsb ▸ westPipe_ne_southPipe D p'.1 p'.2) with h | h
      · exact h
      · exfalso; apply hsw
        exact (isSwappable_iff_order hred p').mpr ⟨not_isCross_slidePos hsl, Or.inl (hsb ▸ h)⟩
  have hbk : b < k := isAligned_lt_pipe hal
  have hnw_p' : IsNorthwestOfPipe D k p' := by
    have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal_u.1 hal_u.2.1 hbk.ne
    exact (isNorthwestOfPipe_iff D k p').mpr ⟨by rw [slidePos_fst]; exact hnw'.1.le,
      by rw [slidePos_fst]; exact (slidePos_snd_lt hsl).le.trans hnw'.2.1.le⟩
  have hbump_p' : ¬ isCross D p' := not_isCross_slidePos hsl
  have hav := (avoids132_def π).mp ((isDominant_iff_avoids132 π).mp hπ)
  have hinv_ab : (a, b) ∈ inversionFinset (π * D.wirePerm⁻¹) := by
    cases kind with
    | A =>
      have hak_not : (a, k) ∉ inversionFinset D.wirePerm⁻¹ := fun h ↦
        hnot_al ((isAligned_def π .A k D p').mpr ⟨hbump_p', hnw_p', h⟩)
      have hak_co : (a, k) ∈ coInversionSet D.wirePerm⁻¹ :=
        (mem_inversionFinset_or_coInversionSet D.wirePerm⁻¹ (hab.trans hbk)).resolve_left hak_not
      have hbk_inv : (b, k) ∈ inversionFinset D.wirePerm⁻¹ := hal_u.2.2
      have hbk_co : (b, k) ∈ coInversionSet (π * D.wirePerm⁻¹) :=
        inversionFinset_subset_iff_inv_inversionFinset_subset_coInversionSet.mp
          (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hbk_inv
      have h1 := (mem_coInversionSet_iff.mp hak_co).2
      have h2 := (mem_inversionFinset_iff.mp hbk_inv).2
      have h3 := (mem_coInversionSet_iff.mp hbk_co).2
      dsimp only at h1 h2 h3
      refine (mem_inversionFinset_or_coInversionSet (π * D.wirePerm⁻¹) hab).resolve_right
        fun hco ↦ ?_
      have h4 := (mem_coInversionSet_iff.mp hco).2
      dsimp only at h4
      exact hav _ _ _ h1 h2 ⟨h4, h3⟩
    | B =>
      have hcut : p'.1 < lehmerCode π⁻¹
          ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := by
        rw [slidePos_fst]; exact hal_u.2.2.2
      have hak_not : (a, k) ∉ coInversionSet (π * D.wirePerm⁻¹) := fun h ↦
        hnot_al ((isAligned_def π .B k D p').mpr ⟨hbump_p', hnw_p', h, hcut⟩)
      have hak_inv : (a, k) ∈ inversionFinset (π * D.wirePerm⁻¹) :=
        (mem_inversionFinset_or_coInversionSet (π * D.wirePerm⁻¹) (hab.trans hbk)).resolve_right
          hak_not
      have hak_co_w : (a, k) ∈ coInversionSet D.wirePerm⁻¹ :=
        inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
          (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hak_inv
      have hbk_co : (b, k) ∈ coInversionSet (π * D.wirePerm⁻¹) := hal_u.2.2.1
      have h1 := (mem_coInversionSet_iff.mp hak_co_w).2
      have h2 := (mem_inversionFinset_iff.mp hak_inv).2
      have h3 := (mem_coInversionSet_iff.mp hbk_co).2
      dsimp only at h1 h2 h3
      have hco_ab_w : (a, b) ∈ coInversionSet D.wirePerm⁻¹ := by
        refine (mem_inversionFinset_or_coInversionSet D.wirePerm⁻¹ hab).resolve_left fun hinv ↦ ?_
        have h4 := (mem_inversionFinset_iff.mp hinv).2
        dsimp only at h4
        exact hav _ _ _ h4 h1 ⟨h3, h2⟩
      exact mem_inversionFinset_iff.mpr ⟨hab, h3.trans h2⟩
  have hdom_p' : IsDominatedPos D π p' := by
    rw [isDominatedPos_def, hsb]
    cases kind with
    | A =>
      have hbk_inv : (b, k) ∈ inversionFinset D.wirePerm⁻¹ := hal_u.2.2
      have hsp := crossingPos_spec_of_lt hred hbk hbk_inv
      have hq_cross : isCross D (crossingPos D b k) :=
        (crossingPos_spec hred hbk.ne (by rwa [min_eq_left hbk.le, max_eq_right hbk.le])).1
      have hq_dom := isDominatedPos_of_isCross hred hπ hwπ hq_cross
      rw [isDominatedPos_def, hsp.2.2.2.2.2.1] at hq_dom
      have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal_u.1 hal_u.2.1 hbk
      have hle_q : p.1 < (crossingPos D b k).1 := by
        by_contra! hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have h1 : enterCol D k p.1 < enterCol D (westPipe D p.1 p.2) p.1 :=
            hsp.2.2.2.2.2.2.2.2.2 p.1 hlt
              (isNorthwestOfPipe_lt_inv_of_bump hal_u.1 hal_u.2.1 hbk.ne).1.le
          have h2 : enterCol D (westPipe D p.1 p.2) p.1 < enterCol D k p.1 := hlt_col p.1 le_rfl
          omega
        · have hs1 : southPipe D p.1 (crossingPos D b k).2 = b := by
            rw [← heq]; exact hsp.2.2.2.2.2.1
          have hce := southPipe_injective_in_row D p.1
            (hs1.trans (by rw [← slidePos_fst D p]; exact hsb.symm))
          apply hbump_p'
          have : p' = crossingPos D b k := Prod.ext ((slidePos_fst D p).trans heq.symm) hce.symm
          rwa [this]
      rw [slidePos_fst]
      exact hle_q.trans hq_dom
    | B =>
      have hcut : p'.1 < lehmerCode π⁻¹
          ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := by
        rw [slidePos_fst]; exact hal_u.2.2.2
      have hanti : Antitone (lehmerCode π⁻¹) :=
        (isDominant_iff π⁻¹).mp ((isDominant_inv_iff π).mpr hπ)
      have hbk_lt := (mem_coInversionSet_iff.mp hal_u.2.2.1).2
      dsimp only at hbk_lt
      exact lt_of_lt_of_le hcut (hanti hbk_lt.le)
  refine mem_partZero_iff.mpr ⟨(mem_deltaPDPairs_iff_of_mem hπn).mpr
    ⟨mem_reducedPipeDreams_iff.mpr ⟨hred, rfl⟩, hdom_p', hbump_p'⟩, ?_⟩
  rwa [hsb]

/-- Proposition (`prop:phi props`): basic invariants, strict region contraction, and terminal
`partZero` membership for `phiStep`. -/
theorem phiStep_props {n k : ℕ} {π : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced) (hwπ : LeftWeakLE D.wirePerm π)
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    let res := phiStep π kind k D p
    res.1.IsReduced ∧
    res.1.wirePerm = D.wirePerm ∧
    westPipe res.1 res.2.1 res.2.2 ≤ westPipe D p.1 p.2 ∧
    southPipe res.1 res.2.1 res.2.2 ≠ k ∧
    sigmaRegion π kind k res.1 res.2 ⊂ sigmaRegion π kind k D p ∧
    (¬ IsAligned π kind k res.1 res.2 → res ∈ partZero n π D.wirePerm) := by
  intro res
  have hal_u := (isAligned_def π kind k D p).mp hal
  set p' := slidePos D p
  have hsl := isAligned_isSlidable hπ hal
  have hsb : southPipe D p'.1 p'.2 = westPipe D p.1 p.2 := southPipe_slidePos hsl
  have hbk : westPipe D p.1 p.2 < k := isAligned_lt_pipe hal
  by_cases hbr : IsSwappable D p' ∧ IsAligned π kind k (swapPD D p') (swapTarget D p')
  · have hres : res = (swapPD D p', swapTarget D p') := by
      dsimp only [res]; rw [phiStep_def]; exact ite_eq_left hbr
    have hsp := swapPD_spec hred hbr.1
    refine ⟨hres ▸ hsp.2.2.2.2.1, hres ▸ hsp.2.2.2.1, ?_, ?_, ?_,
      fun hnot ↦ by rw [hres] at hnot; exact absurd hbr.2 hnot⟩
    · rw [hres]; dsimp only; rw [hsp.2.2.2.2.2.1, hsb]
    · rw [hres]; dsimp only; rw [hsp.2.2.2.2.2.2.1]
      intro hak
      have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal_u.1 hal_u.2.1 hbk
      rcases hsp.2.2.2.2.2.2.2 with ⟨hab, _⟩ | ⟨hba, hqpr, _⟩
      · rw [hsb, hak] at hab; omega
      · have hinv_ba : (westPipe D p.1 p.2, k) ∈ inversionFinset D.wirePerm⁻¹ := by
          have := (isSwappable_def D p').mp hbr.1 |>.2
          rwa [hsb, hak, min_eq_right hbk.le, max_eq_left hbk.le] at this
        have hsp_ba := crossingPos_spec_of_lt hred hbk hinv_ba
        have hq_eq : swapTarget D p' = crossingPos D (westPipe D p.1 p.2) k :=
          (swapTarget_def D p').trans (by rw [hsb, hak, crossingPos_symm])
        rw [← hq_eq] at hsp_ba
        have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal_u.1 hal_u.2.1 hbk.ne
        rw [slidePos_fst] at hqpr
        have h1 := hsp_ba.2.2.2.2.2.2.2.2.2 p.1 hqpr hnw'.1.le
        have h2 := hlt_col p.1 le_rfl
        omega
    · rw [hres]; exact phiStep_sigma_subset_of_swap hπ hred hal hbr.1 hbr.2
  · have hres : res = (D, p') := by
      dsimp only [res]; rw [phiStep_def]; exact ite_eq_right hbr
    have hab : westPipe D p'.1 p'.2 < westPipe D p.1 p.2 := by
      by_cases hsw : IsSwappable D p'
      · exact not_isAligned_step_cross hπ hred hal hsw (fun h ↦ hbr ⟨hsw, h⟩)
      · rcases lt_or_gt_of_ne (hsb ▸ westPipe_ne_southPipe D p'.1 p'.2) with h | h
        · exact h
        · exfalso; apply hsw
          exact (isSwappable_iff_order hred p').mpr ⟨not_isCross_slidePos hsl, Or.inl (hsb ▸ h)⟩
    refine ⟨hres ▸ hred, hres ▸ rfl, ?_, ?_, ?_, fun hnot ↦
      phiStep_mem_partZero hπ hπn hred hwπ hal hnot⟩
    · rw [hres]; exact hab.le
    · rw [hres]; dsimp only; rw [hsb]; exact hbk.ne
    · rw [hres]; exact phiStep_sigma_subset_of_slide hπ hred hal hbr

end SigmaAndStep

section PhiIterationAndMaps

/-- Iterated application `phiStep^m` starting from `(D, p)`. -/
noncomputable def phiSeq {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : ℕ → PipeDream n × (ℕ × ℕ)
  | 0 => (D, p)
  | m + 1 =>
    let cur := phiSeq π kind k D p m
    phiStep π kind k cur.1 cur.2

@[simp]
theorem phiSeq_zero {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : phiSeq π kind k D p 0 = (D, p) := by rw [phiSeq]

@[simp]
theorem phiSeq_succ {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) (m : ℕ) :
    phiSeq π kind k D p (m + 1) =
      phiStep π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2 := by rw [phiSeq]

private lemma phiSeq_invariant {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ} :
    ∀ m : ℕ, (∀ j < m, IsAligned π kind k (phiSeq π kind k D p j).1
      (phiSeq π kind k D p j).2) →
      (phiSeq π kind k D p m).1.IsReduced ∧
      (phiSeq π kind k D p m).1.wirePerm = D.wirePerm ∧
      (sigmaRegion π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2).card + m ≤
        (sigmaRegion π kind k D p).card := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hred, rfl, by simp⟩
  | succ m ih =>
    intro hm
    have ih' := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hcur_al := hm m (Nat.lt_succ_self m)
    have hcur_red := ih'.1
    have hcur_w : LeftWeakLE (phiSeq π kind k D p m).1.wirePerm π := ih'.2.1 ▸ hwπ
    have hstep := phiStep_props hπ hπn hcur_red hcur_w hcur_al
    have hcard : (sigmaRegion π kind k (phiSeq π kind k D p (m + 1)).1
        (phiSeq π kind k D p (m + 1)).2).card <
        (sigmaRegion π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2).card :=
      Finset.card_lt_card hstep.2.2.2.2.1
    refine ⟨hstep.1, hstep.2.1.trans ih'.2.1, ?_⟩
    omega

/-- Corollary (`cor:phi terminates`): starting from any `(kind, k)`-aligned reduced pair `(D, p)`
with `D.wirePerm ≤_L π`, `phiSeq` reaches a non-aligned pair in `partZero` at some step `m ≥ 1`. -/
theorem phiSeq_terminates {n k : ℕ} {π : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced) (hwπ : LeftWeakLE D.wirePerm π)
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    ∃ m ≥ 1,
      ¬ IsAligned π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2 ∧
      (∀ j < m, IsAligned π kind k (phiSeq π kind k D p j).1 (phiSeq π kind k D p j).2) ∧
      phiSeq π kind k D p m ∈ partZero n π D.wirePerm := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧
      ¬ IsAligned π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2 := by
    by_contra! hno
    have hall : ∀ j < (sigmaRegion π kind k D p).card + 1,
        IsAligned π kind k (phiSeq π kind k D p j).1 (phiSeq π kind k D p j).2 := fun j _ ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hal
      · exact hno j hj
    have hinv := phiSeq_invariant hπ hπn hred hwπ ((sigmaRegion π kind k D p).card + 1) hall
    omega
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hlt : ∀ j < m,
      IsAligned π kind k (phiSeq π kind k D p j).1 (phiSeq π kind k D p j).2 := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact hal
    · by_contra hnot
      exact Nat.find_min hex hj ⟨hj_pos, hnot⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm'_inv := phiSeq_invariant hπ hπn hred hwπ m' fun j hj ↦
    hlt j (by rw [hm']; exact Nat.lt_succ_of_lt hj)
  have hm'_al := hlt m' (by rw [hm']; exact Nat.lt_succ_self m')
  have hstep := phiStep_props hπ hπn hm'_inv.1 (hm'_inv.2.1 ▸ hwπ) hm'_al
  have hmem := hstep.2.2.2.2.2 (by rw [← phiSeq_succ, ← hm']; exact hm_spec.2)
  rw [hm'_inv.2.1, ← phiSeq_succ, ← hm'] at hmem
  exact ⟨m, hm_spec.1, hm_spec.2, hlt, hmem⟩

/-- First termination index `m ≥ 1` where `phiSeq` is no longer `(kind, k)`-aligned. -/
noncomputable def phiTermIdx {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : ℕ :=
  @dite _
    (∃ m ≥ 1, ¬ IsAligned π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 0)

/-- Terminal `(kind, k)`-chain pair `phiSeq π kind k D p (phiTermIdx π kind k D p)`. -/
noncomputable def phiEnd {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n × (ℕ × ℕ) :=
  phiSeq π kind k D p (phiTermIdx π kind k D p)

theorem phiEnd_def {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (D : PipeDream n) (p : ℕ × ℕ) :
    phiEnd π kind k D p = phiSeq π kind k D p (phiTermIdx π kind k D p) := by rw [phiEnd]

theorem phiTermIdx_spec {n k : ℕ} {π : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced) (hwπ : LeftWeakLE D.wirePerm π)
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    let m := phiTermIdx π kind k D p
    1 ≤ m ∧
    ¬ IsAligned π kind k (phiEnd π kind k D p).1 (phiEnd π kind k D p).2 ∧
    (∀ j < m, IsAligned π kind k (phiSeq π kind k D p j).1 (phiSeq π kind k D p j).2) ∧
    (phiEnd π kind k D p).1.IsReduced ∧
    (phiEnd π kind k D p).1.wirePerm = D.wirePerm ∧
    phiEnd π kind k D p ∈ partZero n π D.wirePerm := by
  classical
  have hterm := phiSeq_terminates hπ hπn hred hwπ hal
  have hex : ∃ m ≥ 1,
      ¬ IsAligned π kind k (phiSeq π kind k D p m).1 (phiSeq π kind k D p m).2 :=
    ⟨hterm.choose, hterm.choose_spec.1, hterm.choose_spec.2.1⟩
  have hm_eq : phiTermIdx π kind k D p = @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
    rw [phiTermIdx, dite_eq_left hex]
  have hm_spec : 1 ≤ phiTermIdx π kind k D p ∧
      ¬ IsAligned π kind k (phiEnd π kind k D p).1 (phiEnd π kind k D p).2 := by
    rw [phiEnd_def, hm_eq]
    exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hlt : ∀ j < phiTermIdx π kind k D p,
      IsAligned π kind k (phiSeq π kind k D p j).1 (phiSeq π kind k D p j).2 := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact hal
    · by_contra hnot
      rw [hm_eq] at hj
      exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex j hj ⟨hj_pos, hnot⟩
  obtain ⟨m', hm'⟩ : ∃ m', phiTermIdx π kind k D p = m' + 1 :=
    ⟨phiTermIdx π kind k D p - 1, by omega⟩
  have hm'_inv := phiSeq_invariant hπ hπn hred hwπ m' fun j hj ↦
    hlt j (by rw [hm']; exact Nat.lt_succ_of_lt hj)
  have hm'_al := hlt m' (by rw [hm']; exact Nat.lt_succ_self m')
  have hstep := phiStep_props hπ hπn hm'_inv.1 (hm'_inv.2.1 ▸ hwπ) hm'_al
  have hmem := hstep.2.2.2.2.2 (by rw [← phiSeq_succ, ← hm', ← phiEnd_def]; exact hm_spec.2)
  rw [hm'_inv.2.1, ← phiSeq_succ, ← hm', ← phiEnd_def] at hmem
  have hm_inv := phiSeq_invariant hπ hπn hred hwπ (phiTermIdx π kind k D p) hlt
  rw [← phiEnd_def] at hm_inv
  exact ⟨hm_spec.1, hm_spec.2, hlt, hm_inv.1, hm_inv.2.1, hmem⟩

/-- The `Φ_A` branch (`def:Phi_A/B`): swaps `(D, p)` and iterates `phiStep` with `k = west_p`,
then applies `phiZero`. -/
noncomputable def phiA {n : ℕ} (π : SymmInf) (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n :=
  phiZero (phiEnd π .A (westPipe D p.1 p.2) (swapPD D p) (swapTarget D p))

theorem phiA_def {n : ℕ} (π : SymmInf) (D : PipeDream n) (p : ℕ × ℕ) :
    phiA π D p = phiZero (phiEnd π .A (westPipe D p.1 p.2) (swapPD D p) (swapTarget D p)) := by
  rw [phiA]

/-- The `Φ_B` branch (`def:Phi_A/B`): iterates `phiStep` from `(D, p)` with `k = south_p`,
then applies `phiZero`. -/
noncomputable def phiB {n : ℕ} (π : SymmInf) (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n :=
  phiZero (phiEnd π .B (southPipe D p.1 p.2) D p)

theorem phiB_def {n : ℕ} (π : SymmInf) (D : PipeDream n) (p : ℕ × ℕ) :
    phiB π D p = phiZero (phiEnd π .B (southPipe D p.1 p.2) D p) := by
  rw [phiB]

theorem phiA_init_isAligned {n : ℕ} {π w : SymmInf} (hπn : π ∈ symmSubgroup n)
    {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ partA n π w) :
    let Q := swapPD x.1 x.2
    let q := swapTarget x.1 x.2
    let k := westPipe x.1 x.2.1 x.2.2
    IsSwappable x.1 x.2 ∧ Q.IsReduced ∧ Q.wirePerm = w ∧ IsAligned π .A k Q q := by
  obtain ⟨hx_dp, hlt⟩ := mem_partA_iff.mp hx
  obtain ⟨hx_pd, _, hbump⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx_dp
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred, hperm⟩
  have hsw : IsSwappable x.1 x.2 :=
    (isSwappable_iff_order hred x.2).mpr ⟨hbump, Or.inl hlt⟩
  have hsp := swapPD_spec hred hsw
  set Q := swapPD x.1 x.2
  set q := swapTarget x.1 x.2
  set k := westPipe x.1 x.2.1 x.2.2
  have hq_not : ¬ isCross Q q := not_isCross_swapTarget_swapPD hred hsw
  have hqs : southPipe Q q.1 q.2 = k := hsp.2.2.2.2.2.2.1
  have hbp := enterCol_lt_of_bump hq_not
  rw [hqs] at hbp
  have hnw : IsNorthwestOfPipe Q k q := (isNorthwestOfPipe_iff Q k q).mpr
    ⟨hbp.2.1.le, (exitCol_le_enterCol hbp.2.1).trans' (by rw [hbp.2.2.2.1])⟩
  have hinv_qk : (westPipe Q q.1 q.2, k) ∈ inversionFinset Q.wirePerm⁻¹ := by
    have hsw_q := (isSwappable_def Q q).mp (isSwappable_swapPD hred hsw) |>.2
    have hlt_q : westPipe Q q.1 q.2 < k := by rw [hsp.2.2.2.2.2.1]; exact hlt
    rwa [hqs, min_eq_left hlt_q.le, max_eq_right hlt_q.le] at hsw_q
  exact ⟨hsw, hsp.2.2.2.2.1, hsp.2.2.2.1.trans hperm,
    (isAligned_def π .A k Q q).mpr ⟨hq_not, hnw, hinv_qk⟩⟩

theorem phiB_init_isAligned {n : ℕ} {π w : SymmInf} (hπn : π ∈ symmSubgroup n)
    {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ partB n π w) :
    IsAligned π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2 := by
  obtain ⟨hx_dp, hco⟩ := mem_partB_iff.mp hx
  obtain ⟨hx_pd, hdom, hbump⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx_dp
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨_, hperm⟩
  have hbp := enterCol_lt_of_bump hbump
  have hnw : IsNorthwestOfPipe x.1 (southPipe x.1 x.2.1 x.2.2) x.2 :=
    (isNorthwestOfPipe_iff x.1 (southPipe x.1 x.2.1 x.2.2) x.2).mpr
      ⟨hbp.2.1.le, hbp.2.2.2.1.le.trans (exitCol_le_enterCol hbp.2.1)⟩
  rw [isDominatedPos_def] at hdom
  refine (isAligned_def π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2).mpr ⟨hbump, hnw, ?_, hdom⟩
  rwa [hperm]

/-- Global correspondence `Φ : Δ^π PD(w) → coversTarget n π w` (`def:Phi_0`, `def:Phi_A/B`). -/
noncomputable def phiMap (π : SymmInf) {n : ℕ} (x : PipeDream n × (ℕ × ℕ)) : PipeDream n :=
  @ite _ (southPipe x.1 x.2.1 x.2.2 < westPipe x.1 x.2.1 x.2.2) (Classical.propDecidable _)
    (phiA π x.1 x.2)
    (@ite _ ((westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈
        inversionFinset (π * x.1.wirePerm⁻¹)) (Classical.propDecidable _)
      (phiZero x)
      (phiB π x.1 x.2))

theorem phiMap_eq_phiZero {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partZero n π w) : phiMap π x = phiZero x := by
  classical
  obtain ⟨hx_dp, hinv⟩ := mem_partZero_iff.mp hx
  obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff.mp hx_dp)
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨_, hperm⟩
  have hab := (mem_inversionFinset_iff.mp hinv).1
  rw [phiMap, ite_eq_right (by dsimp at hab ⊢; omega), ite_eq_left (hperm ▸ hinv)]

theorem phiMap_eq_phiA {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partA n π w) : phiMap π x = phiA π x.1 x.2 := by
  rw [phiMap, ite_eq_left (mem_partA_iff.mp hx).2]

theorem phiMap_eq_phiB {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partB n π w) : phiMap π x = phiB π x.1 x.2 := by
  classical
  obtain ⟨hx_dp, hco⟩ := mem_partB_iff.mp hx
  obtain ⟨hx_pd, _, _⟩ := mem_deltaPDPairs_iff.mp hx_dp
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨_, hperm⟩
  have hab := (mem_coInversionSet_iff.mp hco).1
  have hnot_inv : (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∉
      inversionFinset (π * x.1.wirePerm⁻¹) := fun hinv ↦ by
    rw [hperm] at hinv
    have h1 := (mem_inversionFinset_iff.mp hinv).2
    have h2 := (mem_coInversionSet_iff.mp hco).2
    dsimp only at h1 h2
    omega
  rw [phiMap, ite_eq_right (by dsimp at hab ⊢; omega), ite_eq_right hnot_inv]

theorem phiMap_mem_coversTarget {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ deltaPDPairs n π w) :
    phiMap π x ∈ coversTarget n π w := by
  rw [← partZero_union_partA_union_partB] at hx
  rcases Finset.mem_union.mp hx with hx0A | hxB
  · rcases Finset.mem_union.mp hx0A with hx0 | hxA
    · rw [phiMap_eq_phiZero hx0]
      exact (phiZero_mem_coversTarget hπn hwπ hx0).1
    · rw [phiMap_eq_phiA hxA, phiA_def]
      obtain ⟨_, hred_q, hperm_q, hal_q⟩ := phiA_init_isAligned hπn hxA
      have hterm := phiTermIdx_spec hπ hπn hred_q (hperm_q ▸ hwπ) hal_q
      have hend : phiEnd π .A (westPipe x.1 x.2.1 x.2.2) (swapPD x.1 x.2) (swapTarget x.1 x.2) ∈
          partZero n π w := hperm_q ▸ hterm.2.2.2.2.2
      exact (phiZero_mem_coversTarget hπn hwπ hend).1
  · rw [phiMap_eq_phiB hxB, phiB_def]
    obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partB_iff.mp hxB).1
    rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred, hperm⟩
    have hal := phiB_init_isAligned hπn hxB
    have hterm := phiTermIdx_spec hπ hπn hred (hperm ▸ hwπ) hal
    have hend : phiEnd π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2 ∈ partZero n π w :=
      hperm ▸ hterm.2.2.2.2.2
    exact (phiZero_mem_coversTarget hπn hwπ hend).1

end PhiIterationAndMaps

section PhiWeights

private lemma rowWeight_insertCross {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ}
    (hbump : ¬ isCross D p) (hu : p.1 + p.2 + 1 < n) :
    (insertCross D p).rowWeight = D.rowWeight + Finsupp.single p.1 1 := by
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hp_not : p₀ ∉ D.crossings := fun h ↦
    hbump ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hcross : (insertCross D p).crossings = insert p₀ D.crossings := by
    rw [insertCross_eq_toggleCross D hbump hu, crossings_toggleCross, ite_eq_right hp_not]
  ext i
  rw [Finsupp.add_apply, Finsupp.single_apply, PipeDream.rowWeight_apply, D.rowWeight_apply,
    hcross, Finset.filter_insert]
  by_cases hi : p.1 = i
  · rw [ite_eq_left (by simp [p₀, hi]), ite_eq_left hi,
      Finset.card_insert_of_notMem (fun h ↦ hp_not (Finset.mem_filter.mp h).1)]
  · rw [ite_eq_right (by simp [p₀, hi]), ite_eq_right hi, add_zero]

private lemma rowWeight_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    (swapPD D p).rowWeight + Finsupp.single (swapTarget D p).1 1 =
      D.rowWeight + Finsupp.single p.1 1 := by
  have hsp := swapPD_spec hred hsw
  have hsw' := (isSwappable_def D p).mp hsw
  have hp_upper := hsp.1
  have hq_cross := hsp.2.1
  have hp_ne_q := hsp.2.2.1
  have hqu := isCross_lt_upper hq_cross
  have hq1 : (swapTarget D p).1 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : (swapTarget D p).2 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, hc, _⟩; exact hc
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  set q₀ : Fin n × Fin n := (⟨(swapTarget D p).1, hq1⟩, ⟨(swapTarget D p).2, hq2⟩)
  have hp_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hp_not_q : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq_in]
    exact fun h ↦ hp_not (Finset.mem_of_mem_erase h)
  have hcross : (swapPD D p).crossings = insert p₀ (D.crossings.erase q₀) := by
    rw [swapPD_eq_toggle_q_p D hsw'.1 hp_upper hq_cross hp_ne_q, crossings_toggleCross,
      ite_eq_right hp_not_q, crossings_toggleCross, ite_eq_left hq_in]
  ext i
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
    PipeDream.rowWeight_apply, D.rowWeight_apply, hcross, Finset.filter_insert]
  have hp_not_er : p₀ ∉ (D.crossings.erase q₀).filter fun q ↦ q.1.val = i := fun h ↦
    hp_not (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have hq_er : ((D.crossings.erase q₀).filter fun q ↦ q.1.val = i).card +
      (if (swapTarget D p).1 = i then 1 else 0) =
      (D.crossings.filter fun q ↦ q.1.val = i).card := by
    rw [Finset.filter_erase]
    by_cases hqi : (swapTarget D p).1 = i
    · rw [ite_eq_left hqi]
      exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hq_in, hqi⟩)
    · rw [ite_eq_right hqi, add_zero]
      exact congrArg Finset.card (Finset.erase_eq_of_notMem fun h ↦ hqi (Finset.mem_filter.mp h).2)
  by_cases hpi : p.1 = i
  · rw [ite_eq_left (by simp [p₀, hpi]), ite_eq_left hpi, Finset.card_insert_of_notMem hp_not_er]
    omega
  · rw [ite_eq_right (by simp [p₀, hpi]), ite_eq_right hpi, add_zero]
    exact hq_er

private lemma rowWeight_phiSeq {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ} :
    ∀ m : ℕ, (∀ j < m, IsAligned π kind k (phiSeq π kind k D p j).1
      (phiSeq π kind k D p j).2) →
      (phiSeq π kind k D p m).1.rowWeight +
        Finsupp.single (phiSeq π kind k D p m).2.1 1 = D.rowWeight + Finsupp.single p.1 1 := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hinv := phiSeq_invariant hπ hπn hred hwπ m fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hcur_al := hm m (Nat.lt_succ_self m)
    rw [phiSeq_succ, phiStep_def]
    set cur := phiSeq π kind k D p m
    set p' := slidePos cur.1 cur.2
    dsimp only
    split_ifs with hbr
    · have hsw := rowWeight_swapPD hinv.1 hbr.1
      rw [slidePos_fst] at hsw
      rw [hsw]
      exact ih'
    · rw [slidePos_fst]
      exact ih'

/-- Row-weight relation for `phiMap` (`prop:Phi weights`): `phiMap π x` adds one crossing in row
`x.2.1` to `x.1.rowWeight`. -/
theorem phiMap_rowWeight {n : ℕ} {π w : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ deltaPDPairs n π w) :
    (phiMap π x).rowWeight = x.1.rowWeight + Finsupp.single x.2.1 1 := by
  rw [← partZero_union_partA_union_partB] at hx
  rcases Finset.mem_union.mp hx with hx0A | hxB
  · rcases Finset.mem_union.mp hx0A with hx0 | hxA
    · rw [phiMap_eq_phiZero hx0, phiZero_def]
      obtain ⟨_, hdom, hbump⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hx0).1
      exact rowWeight_insertCross hbump (isDominatedPos_lt_upper hπn hdom)
    · rw [phiMap_eq_phiA hxA, phiA_def, phiZero_def]
      obtain ⟨hsw, hred_q, hperm_q, hal_q⟩ := phiA_init_isAligned hπn hxA
      have hterm := phiTermIdx_spec hπ hπn hred_q (hperm_q ▸ hwπ) hal_q
      have hend_dp := (mem_partZero_iff.mp hterm.2.2.2.2.2).1
      obtain ⟨_, hdom_e, hbump_e⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hend_dp
      rw [rowWeight_insertCross hbump_e (isDominatedPos_lt_upper hπn hdom_e), phiEnd_def,
        rowWeight_phiSeq hπ hπn hred_q (hperm_q ▸ hwπ) _ hterm.2.2.1]
      obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partA_iff.mp hxA).1
      rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred_x, _⟩
      exact rowWeight_swapPD hred_x hsw
  · rw [phiMap_eq_phiB hxB, phiB_def, phiZero_def]
    obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partB_iff.mp hxB).1
    rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred_x, hperm_x⟩
    have hal := phiB_init_isAligned hπn hxB
    have hterm := phiTermIdx_spec hπ hπn hred_x (hperm_x ▸ hwπ) hal
    have hend_dp := (mem_partZero_iff.mp hterm.2.2.2.2.2).1
    obtain ⟨_, hdom_e, hbump_e⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hend_dp
    rw [rowWeight_insertCross hbump_e (isDominatedPos_lt_upper hπn hdom_e), phiEnd_def]
    exact rowWeight_phiSeq hπ hπn hred_x (hperm_x ▸ hwπ) _ hterm.2.2.1

/-- Proposition (`prop:Phi weights`, denominator-free polynomial form over any `[CommRing R]`):
`y_{x.2.1} * pipeDreamPaddedWeight R π (phiMap π x) = x_{x.2.1} * pipeDreamPaddedWeight R π x.1`.
-/
theorem phiMap_paddedWeight_eq (R : Type*) [CommRing R] {n : ℕ} {π w : SymmInf}
    (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π)
    {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ deltaPDPairs n π w) :
    MvPolynomial.X (Sum.inr x.2.1) * pipeDreamPaddedWeight R π (phiMap π x) =
      MvPolynomial.X (Sum.inl x.2.1) * pipeDreamPaddedWeight R π x.1 := by
  obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred_d, hperm_d⟩
  have hcov := mem_coversTarget_iff.mp (phiMap_mem_coversTarget hπ hπn hwπ hx)
  set Q := phiMap π x
  rw [pipeDreamPaddedWeight_eq_padPoly R hcov.1 hπ hπn
      ((leftBruhatCoverUnder_def _ _ _).mp hcov.2).2,
    pipeDreamPaddedWeight_eq_padPoly R hred_d hπ hπn (hperm_d ▸ hwπ),
    Q.weight_def, x.1.weight_def, padPoly_monomial, padPoly_monomial,
    MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : R)) (Finsupp.ext fun s ↦ ?_)
  have hrow := phiMap_rowWeight hπ hπn hwπ hx
  have hle_q : ∀ i : ℕ, Q.rowWeight i ≤ lehmerCode π i := fun i ↦ by
    rw [← card_crossCoords_row Q i, ← card_dominatedPositions_row hπ hπn (D := Q)]
    exact Finset.card_le_card
      (Finset.filter_subset_filter _
        (crossCoords_subset_dominatedPositions hcov.1 hπ hπn
          ((leftBruhatCoverUnder_def _ _ _).mp hcov.2).2))
  rcases s with i | i
  · simp only [Finsupp.add_apply]
    have h1 : (Finsupp.single (Sum.inr x.2.1 : ℕ ⊕ ℕ) (1 : ℕ)) (Sum.inl i) = 0 :=
      Finsupp.single_apply_eq_zero.mpr fun h ↦ by cases h
    have h2 : (Finsupp.single (Sum.inl x.2.1 : ℕ ⊕ ℕ) (1 : ℕ)) (Sum.inl i) =
        if x.2.1 = i then 1 else 0 := by
      simp [Finsupp.single_apply]
    have h3 : ∀ v : ℕ →₀ ℕ,
        (v.embDomain (⟨Sum.inr, Sum.inr_injective⟩ : ℕ ↪ ℕ ⊕ ℕ)) (Sum.inl i) = 0 := fun v ↦
      Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, h⟩; cases h)
    have h4 : ∀ v : ℕ →₀ ℕ,
        (v.embDomain (⟨Sum.inl, Sum.inl_injective⟩ : ℕ ↪ ℕ ⊕ ℕ)) (Sum.inl i) = v i := fun v ↦
      Finsupp.embDomain_apply_self (⟨Sum.inl, Sum.inl_injective⟩ : ℕ ↪ ℕ ⊕ ℕ) v i
    rw [h1, h2, h3, h3, h4, h4, hrow, Finsupp.add_apply, Finsupp.single_apply]
    omega
  · simp only [Finsupp.add_apply]
    have h1 : (Finsupp.single (Sum.inr x.2.1 : ℕ ⊕ ℕ) (1 : ℕ)) (Sum.inr i) =
        if x.2.1 = i then 1 else 0 := by
      simp [Finsupp.single_apply]
    have h2 : (Finsupp.single (Sum.inl x.2.1 : ℕ ⊕ ℕ) (1 : ℕ)) (Sum.inr i) = 0 :=
      Finsupp.single_apply_eq_zero.mpr fun h ↦ by cases h
    have h3 : ∀ v : ℕ →₀ ℕ,
        (v.embDomain (⟨Sum.inl, Sum.inl_injective⟩ : ℕ ↪ ℕ ⊕ ℕ)) (Sum.inr i) = 0 := fun v ↦
      Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, h⟩; cases h)
    have h4 : ∀ v : ℕ →₀ ℕ,
        (v.embDomain (⟨Sum.inr, Sum.inr_injective⟩ : ℕ ↪ ℕ ⊕ ℕ)) (Sum.inr i) = v i := fun v ↦
      Finsupp.embDomain_apply_self (⟨Sum.inr, Sum.inr_injective⟩ : ℕ ↪ ℕ ⊕ ℕ) v i
    rw [h1, h2, h3, h3, h4, h4, Finsupp.tsub_apply, Finsupp.tsub_apply, hrow,
      Finsupp.add_apply, Finsupp.single_apply]
    have hle_i := hle_q i
    rw [hrow, Finsupp.add_apply, Finsupp.single_apply] at hle_i
    by_cases hi : x.2.1 = i <;> simp only [hi, ↓reduceIte] at hle_i ⊢ <;> omega

/-- Proposition (`prop:Phi weights`, fraction-field identity over
`FractionRing (MvPolynomial (ℕ ⊕ ℕ) R)`). -/
theorem phiMap_paddedWeight_div_eq (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} {π w : SymmInf}
    (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π)
    {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ deltaPDPairs n π w) :
    let K := FractionRing (MvPolynomial (ℕ ⊕ ℕ) R)
    let ι := algebraMap (MvPolynomial (ℕ ⊕ ℕ) R) K
    (ι (MvPolynomial.X (Sum.inl x.2.1)) / ι (MvPolynomial.X (Sum.inr x.2.1))) *
        ι (pipeDreamPaddedWeight R π x.1) =
      ι (pipeDreamPaddedWeight R π (phiMap π x)) := by
  intro K ι
  have hy : ι (MvPolynomial.X (Sum.inr x.2.1)) ≠ 0 := fun h ↦
    MvPolynomial.X_ne_zero (Sum.inr x.2.1)
      ((IsFractionRing.to_map_eq_zero_iff (R := MvPolynomial (ℕ ⊕ ℕ) R) (K := K)).mp h)
  have hmul := congrArg ι (phiMap_paddedWeight_eq R hπ hπn hwπ hx)
  rw [map_mul, map_mul] at hmul
  rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hy]

end PhiWeights

end Papers.arxiv_2508_11879
