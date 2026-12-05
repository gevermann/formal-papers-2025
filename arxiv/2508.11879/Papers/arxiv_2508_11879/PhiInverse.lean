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

public import Papers.arxiv_2508_11879.PhiConstruction

/-!
# Image, Inverse Step, and Fiber Bijections for $\Phi_A$ and $\Phi_B$

Formalizes Section 4.3 (up to `prop:Phi_A/B bijection`) of Dennin (`arXiv:2508.11879`):
well-definedness of the index maps sending `(P, p) ∈ Φ_*⁻¹(Q)` to `k ∈ *(w, t_{ab} w)`
(`lem:Phi_A/B image`), the inverse step operator `phiStepInv` and unique predecessor theorem
(`lem:Phi_A/B inverse`), and the fiber bijections `Φ_A⁻¹(Q) ≃ A(w, t_{ab} w)` and
`Φ_B⁻¹(Q) ≃ B(w, t_{ab} w)` (`prop:Phi_A/B bijection`).

## Main declarations

- `phiA_mem_coverSetA`, `phiB_mem_coverSetB` (`lem:Phi_A/B image`).
- `phiStepInv`, `phiStepInv_spec`, `phiStep_eq_imp_eq_phiStepInv`, `phiStep_inv_existsUnique`
  (`lem:Phi_A/B inverse`).
- `phiInvSeq`, `phiInvTerm`, `phiABPreimage`, `phiA_fiber_bijOn`, `phiB_fiber_bijOn`
  (`prop:Phi_A/B bijection`).

## Source correspondence

Corresponds to `4_delta_bijection.tex` (§4.3 `lem:Phi_A/B image`,
`lem:Phi_A/B inverse`, and `prop:Phi_A/B bijection`).

## Formalization Notes

None (uses the sharp `phiStep` from `PhiConstruction.lean`).
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_apply_inv_self₇ (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_inv_apply_self₇ (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

section ImageLemma

private lemma phiZero_fiber_labels {n : ℕ} {π w : SymmInf} (hπn : π ∈ symmSubgroup n)
    (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ partZero n π w)
    {Q : PipeDream n} (hQ : phiZero x = Q) :
    let ab := bruhatCoverPair w Q.wirePerm
    westPipe x.1 x.2.1 x.2.2 = ab.1 ∧
    southPipe x.1 x.2.1 x.2.2 = ab.2 ∧
    ab.1 < ab.2 ∧
    Q.wirePerm = swapPerm ab.1 ab.2 * w := by
  have hmc := phiZero_mem_coversTarget hπn hwπ hx
  rw [hQ] at hmc
  obtain ⟨_, hcov⟩ := mem_coversTarget_iff.mp hmc.1
  have hbs := bruhatCoverPair_spec ((leftBruhatCoverUnder_def _ _ _).mp hcov).1
  have hmul : swapPerm (westPipe x.1 x.2.1 x.2.2) (southPipe x.1 x.2.1 x.2.2) =
      swapPerm (bruhatCoverPair w Q.wirePerm).1 (bruhatCoverPair w Q.wirePerm).2 :=
    mul_right_cancel (hmc.2.2.symm.trans hbs.2.1)
  obtain ⟨h1, h2⟩ := eq_of_swapPerm_eq_of_lt hmc.2.1 hbs.1 hmul
  exact ⟨h1, h2, hbs.1, hbs.2.1⟩

private lemma phiEnd_last_slide {n k : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {kind : PairKind} {D : PipeDream n}
    (hred : D.IsReduced) (hw : D.wirePerm = w) {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    let m := phiTermIdx π kind k D p
    let cur := phiSeq π kind k D p (m - 1)
    let fin := phiEnd π kind k D p
    IsAligned π kind k cur.1 cur.2 ∧
    cur.1.IsReduced ∧
    cur.1.wirePerm = w ∧
    fin = (cur.1, slidePos cur.1 cur.2) ∧
    fin ∈ partZero n π w ∧
    ¬ IsAligned π kind k fin.1 fin.2 ∧
    westPipe cur.1 cur.2.1 cur.2.2 = southPipe fin.1 fin.2.1 fin.2.2 := by
  have hspec := phiTermIdx_spec hπ hπn hred (hw ▸ hwπ) hal
  set m := phiTermIdx π kind k D p
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm1 : m - 1 = m' := by omega
  have hlt : ∀ j < m', IsAligned π kind k (phiSeq π kind k D p j).1
      (phiSeq π kind k D p j).2 := fun j hj ↦ hspec.2.2.1 j (by omega)
  have hcur_al := hspec.2.2.1 m' (by omega)
  have hcur_inv : ∀ r ≤ m',
      (phiSeq π kind k D p r).1.IsReduced ∧ (phiSeq π kind k D p r).1.wirePerm = w := by
    intro r hr
    induction r with
    | zero => rw [phiSeq_zero]; exact ⟨hred, hw⟩
    | succ r ih =>
      have hr' := ih (by omega)
      have hstep := phiStep_props hπ hπn hr'.1 (hr'.2 ▸ hwπ) (hlt r (by omega))
      rw [phiSeq_succ]
      exact ⟨hstep.1, hstep.2.1.trans hr'.2⟩
  obtain ⟨hcur_red, hcur_w⟩ := hcur_inv m' le_rfl
  set cur := phiSeq π kind k D p m'
  have hfin_eq : phiEnd π kind k D p = phiStep π kind k cur.1 cur.2 := by
    rw [phiEnd_def, show phiTermIdx π kind k D p = m' + 1 from hm', phiSeq_succ]
  have hnot_br : ¬ (IsSwappable cur.1 (slidePos cur.1 cur.2) ∧
      IsAligned π kind k (swapPD cur.1 (slidePos cur.1 cur.2))
        (swapTarget cur.1 (slidePos cur.1 cur.2))) := by
    rintro ⟨hsw, hal'⟩
    have hstep : phiEnd π kind k D p =
        (swapPD cur.1 (slidePos cur.1 cur.2), swapTarget cur.1 (slidePos cur.1 cur.2)) := by
      rw [hfin_eq, phiStep_def]; exact ite_eq_left ⟨hsw, hal'⟩
    exact hspec.2.1 (hstep ▸ hal')
  have hslide : phiEnd π kind k D p = (cur.1, slidePos cur.1 cur.2) := by
    rw [hfin_eq, phiStep_def]; exact ite_eq_right hnot_br
  have hsl := isAligned_isSlidable hπ hcur_al
  have hsb : southPipe (cur.1, slidePos cur.1 cur.2).1 (cur.1, slidePos cur.1 cur.2).2.1
      (cur.1, slidePos cur.1 cur.2).2.2 = westPipe cur.1 cur.2.1 cur.2.2 := southPipe_slidePos hsl
  dsimp only
  rw [hm1]
  exact ⟨hcur_al, hcur_red, hcur_w, hslide, hw ▸ hspec.2.2.2.2.2, hspec.2.1,
    by rw [hslide]; exact hsb.symm⟩

/-- Lemma (`lem:Phi_A/B image`, `.A` case): if `x ∈ partA n π w` and `phiA π x.1 x.2 = Q`, then
`westPipe x.1 x.2.1 x.2.2 ∈ coverSetA w ab.1 ab.2` where `ab = bruhatCoverPair w Q.wirePerm`. -/
theorem phiA_mem_coverSetA {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partA n π w) :
    let Q := phiA π x.1 x.2
    let ab := bruhatCoverPair w Q.wirePerm
    westPipe x.1 x.2.1 x.2.2 ∈ coverSetA w ab.1 ab.2 := by
  intro Q ab
  obtain ⟨_, hred_q, hperm_q, hal_q⟩ := phiA_init_isAligned hπn hx
  have hlast := phiEnd_last_slide hπ hπn hwπ hred_q hperm_q hal_q
  set fin := phiEnd π .A (westPipe x.1 x.2.1 x.2.2) (swapPD x.1 x.2) (swapTarget x.1 x.2)
  set cur := phiSeq π .A (westPipe x.1 x.2.1 x.2.2) (swapPD x.1 x.2) (swapTarget x.1 x.2)
    (phiTermIdx π .A (westPipe x.1 x.2.1 x.2.2) (swapPD x.1 x.2) (swapTarget x.1 x.2) - 1)
  have hfib := phiZero_fiber_labels hπn hwπ hlast.2.2.2.2.1 (phiA_def π x.1 x.2).symm
  set k := westPipe x.1 x.2.1 x.2.2
  have hlast_al := (isAligned_def π .A k cur.1 cur.2).mp hlast.1
  have hbk : ab.2 < k := by
    rw [← hfib.2.1, ← hlast.2.2.2.2.2.2]
    exact isAligned_lt_pipe hlast.1
  have hcur_inv : (ab.2, k) ∈ inversionFinset w⁻¹ := by
    rw [← hfib.2.1, ← hlast.2.2.2.2.2.2, ← hlast.2.2.1]
    exact hlast_al.2.2
  have hsl := isAligned_isSlidable hπ hlast.1
  have hnw_fin : IsNorthwestOfPipe fin.1 k fin.2 := by
    rw [hlast.2.2.2.1, isNorthwestOfPipe_iff]
    have hnw' := isNorthwestOfPipe_lt_inv_of_bump hlast_al.1 hlast_al.2.1
      (isAligned_lt_pipe hlast.1).ne
    exact ⟨by rw [slidePos_fst]; exact hnw'.1.le,
      by rw [slidePos_fst]; exact (slidePos_snd_lt hsl).le.trans hnw'.2.1.le⟩
  have hfin_bump : ¬ isCross fin.1 fin.2 := by
    rw [hlast.2.2.2.1]; exact not_isCross_slidePos hsl
  have hak_not : (ab.1, k) ∉ inversionFinset w⁻¹ := fun h ↦
    hlast.2.2.2.2.2.1 ((isAligned_def π .A k fin.1 fin.2).mpr ⟨hfin_bump, hnw_fin,
      by rw [hfib.1, hlast.2.2.2.1, hlast.2.2.1]; exact h⟩)
  have hak_co : (ab.1, k) ∈ coInversionSet w⁻¹ :=
    (mem_inversionFinset_or_coInversionSet w⁻¹ (hfib.2.2.1.trans hbk)).resolve_left hak_not
  exact mem_coverSetA_iff.mpr ⟨hbk, (mem_coInversionSet_iff.mp hak_co).2,
    (mem_inversionFinset_iff.mp hcur_inv).2⟩

/-- Lemma (`lem:Phi_A/B image`, `.B` case): if `x ∈ partB n π w` and `phiB π x.1 x.2 = Q`, then
`southPipe x.1 x.2.1 x.2.2 ∈ coverSetB π w ab.1 ab.2` where `ab = bruhatCoverPair w Q.wirePerm`. -/
theorem phiB_mem_coverSetB {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partB n π w) :
    let Q := phiB π x.1 x.2
    let ab := bruhatCoverPair w Q.wirePerm
    southPipe x.1 x.2.1 x.2.2 ∈ coverSetB π w ab.1 ab.2 := by
  intro Q ab
  obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partB_iff.mp hx).1
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred, hperm⟩
  have hal := phiB_init_isAligned hπn hx
  have hlast := phiEnd_last_slide hπ hπn hwπ hred hperm hal
  set fin := phiEnd π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2
  set cur := phiSeq π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2
    (phiTermIdx π .B (southPipe x.1 x.2.1 x.2.2) x.1 x.2 - 1)
  have hfib := phiZero_fiber_labels hπn hwπ hlast.2.2.2.2.1 (phiB_def π x.1 x.2).symm
  set k := southPipe x.1 x.2.1 x.2.2
  have hlast_al := (isAligned_def π .B k cur.1 cur.2).mp hlast.1
  have hbk : ab.2 < k := by
    rw [← hfib.2.1, ← hlast.2.2.2.2.2.2]
    exact isAligned_lt_pipe hlast.1
  have hcur_co : (ab.2, k) ∈ coInversionSet (π * w⁻¹) := by
    rw [← hfib.2.1, ← hlast.2.2.2.2.2.2, ← hlast.2.2.1]
    exact hlast_al.2.2.1
  have hsl := isAligned_isSlidable hπ hlast.1
  have hnw_fin : IsNorthwestOfPipe fin.1 k fin.2 := by
    rw [hlast.2.2.2.1, isNorthwestOfPipe_iff]
    have hnw' := isNorthwestOfPipe_lt_inv_of_bump hlast_al.1 hlast_al.2.1
      (isAligned_lt_pipe hlast.1).ne
    exact ⟨by rw [slidePos_fst]; exact hnw'.1.le,
      by rw [slidePos_fst]; exact (slidePos_snd_lt hsl).le.trans hnw'.2.1.le⟩
  have hfin_bump : ¬ isCross fin.1 fin.2 := by
    rw [hlast.2.2.2.1]; exact not_isCross_slidePos hsl
  have hfin_cut : fin.2.1 < lehmerCode π⁻¹
      ((π : Equiv.Perm ℕ) (((fin.1.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := by
    rw [hlast.2.2.2.1, slidePos_fst, hlast.2.2.1]
    have hcut := hlast_al.2.2.2
    rwa [hlast.2.2.1] at hcut
  have hak_not : (ab.1, k) ∉ coInversionSet (π * w⁻¹) := fun h ↦
    hlast.2.2.2.2.2.1 ((isAligned_def π .B k fin.1 fin.2).mpr ⟨hfin_bump, hnw_fin,
      ⟨by rw [hfib.1, hlast.2.2.2.1, hlast.2.2.1]; exact h, hfin_cut⟩⟩)
  have hak_inv : (ab.1, k) ∈ inversionFinset (π * w⁻¹) :=
    (mem_inversionFinset_or_coInversionSet (π * w⁻¹) (hfib.2.2.1.trans hbk)).resolve_right hak_not
  have hpi_bk : (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ab.2) <
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :=
    (mem_coInversionSet_iff.mp hcur_co).2
  have hpi_ka : (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k) <
      (π : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ab.1) :=
    (mem_inversionFinset_iff.mp hak_inv).2
  exact (mem_coverSetB_iff hfib.2.2.1).mpr ⟨hbk, hpi_bk, hpi_ka⟩

end ImageLemma

section InverseStepLemma

/-- Inverse step operator for `phiStep` (`lem:Phi_A/B inverse`). -/
noncomputable def phiStepInv {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) : PipeDream n × (ℕ × ℕ) :=
  let P := swapPD Q q
  let p := swapTarget Q q
  @ite _
    (IsSwappable Q q ∧ IsNorthwestOfPipe P k p ∧
      match kind with
      | .A => True
      | .B =>
        p.1 < lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))
    (Classical.propDecidable _)
    (P, unslidePos P p) (Q, unslidePos Q q)

theorem phiStepInv_def {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) :
    phiStepInv π kind k Q q =
      let P := swapPD Q q
      let p := swapTarget Q q
      @ite _
        (IsSwappable Q q ∧ IsNorthwestOfPipe P k p ∧
          match kind with
          | .A => True
          | .B => p.1 < lehmerCode π⁻¹
              ((π : Equiv.Perm ℕ) (((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))
        (Classical.propDecidable _)
        (P, unslidePos P p) (Q, unslidePos Q q) := by
  rw [phiStepInv.eq_def]; cases kind <;> rfl

private lemma isNorthwestOfPipe_unslidePos_of_bump {n k : ℕ} {D : PipeDream n}
    (hred : D.IsReduced) {r : ℕ × ℕ} (hbump : ¬ isCross D r)
    (hnw : IsNorthwestOfPipe D k r) (hsk : southPipe D r.1 r.2 < k)
    (hwk : westPipe D r.1 r.2 ≠ k) :
    IsNorthwestOfPipe D k (unslidePos D r) := by
  set a := southPipe D r.1 r.2
  have hnw' := (isNorthwestOfPipe_iff D k r).mp hnw
  have hbp := enterCol_lt_of_bump hbump
  have hrk_strict := isNorthwestOfPipe_lt_inv_of_bump hbump hnw hwk
  rw [isNorthwestOfPipe_iff, unslidePos_fst, unslidePos_snd]
  refine ⟨hrk_strict.1.le, ?_⟩
  by_contra! hlt
  set c := enterCol D k r.1
  have hne_c : r.2 ≠ c := fun h ↦ by
    have hn1 := northPipe_enterCol hnw'.1
    dsimp only [c] at h
    rw [← h, northPipe_eq_westPipe_of_not_isCross hbump] at hn1
    exact hwk hn1
  have hle_rc : r.2 < c := lt_of_le_of_ne hnw'.2 hne_c
  have hbp4 : r.2 = exitCol D (southPipe D r.1 r.2) r.1 := hbp.2.2.2.1
  have hlt' : c < enterCol D (southPipe D r.1 r.2) r.1 := hlt
  have hex_lt : exitCol D (southPipe D r.1 r.2) r.1 ≤ c - 1 := by omega
  have hc_lt : c - 1 < enterCol D (southPipe D r.1 r.2) r.1 := by omega
  have hwest_c : westPipe D r.1 c = a := by
    have hc_eq : c = (c - 1) + 1 := by omega
    rw [hc_eq, westPipe_succ]
    exact eastPipe_eq_of_between_exitCol_enterCol hbp.2.1 hex_lt hc_lt
  have hnorth_c : northPipe D r.1 c = k := northPipe_enterCol hnw'.1
  have hcross_c : isCross D (r.1, c) := by
    by_contra hnot
    exact hsk.ne (hwest_c.symm.trans ((northPipe_eq_westPipe_of_not_isCross hnot).symm.trans
      hnorth_c))
  have hsouth_c : southPipe D r.1 c = k :=
    (northPipe_eq_southPipe_of_isCross hcross_c).symm.trans hnorth_c
  have hlt_cross := southPipe_lt_westPipe_of_isCross hred hcross_c
  rw [hsouth_c, hwest_c] at hlt_cross
  omega

private lemma crossing_of_southPipe_gt {n k : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {r : ℕ × ℕ} (hbump : ¬ isCross D r) (hnw : IsNorthwestOfPipe D k r)
    (hkb : k < southPipe D r.1 r.2) (hwk : westPipe D r.1 r.2 ≠ k) :
    (k, southPipe D r.1 r.2) ∈ inversionFinset D.wirePerm⁻¹ := by
  set b := southPipe D r.1 r.2
  have hnw' := (isNorthwestOfPipe_iff D k r).mp hnw
  by_contra hnot
  have hni := enterCol_lt_of_not_inv_of_isReduced hred hkb hnot
  have hent_r : enterCol D k r.1 < enterCol D b r.1 := hni.2 r.1 hnw'.1
  have hbp := enterCol_lt_of_bump hbump
  have hne_c : r.2 ≠ enterCol D k r.1 := fun h ↦ by
    have hn1 := northPipe_enterCol hnw'.1
    rw [← h, northPipe_eq_westPipe_of_not_isCross hbump] at hn1
    exact hwk hn1
  have hle_rc : r.2 < enterCol D k r.1 := lt_of_le_of_ne hnw'.2 hne_c
  set c := enterCol D k r.1
  have hbp4 : r.2 = exitCol D b r.1 := hbp.2.2.2.1
  have hwest_c : westPipe D r.1 c = b := by
    have hc_eq : c = (c - 1) + 1 := by omega
    rw [hc_eq, westPipe_succ]
    exact eastPipe_eq_of_between_exitCol_enterCol hbp.2.1 (by omega) (by omega)
  have hnorth_c : northPipe D r.1 c = k := northPipe_enterCol hnw'.1
  have hcross_c : isCross D (r.1, c) := by
    by_contra hnot_c
    exact hkb.ne' (hwest_c.symm.trans ((northPipe_eq_westPipe_of_not_isCross hnot_c).symm.trans
      hnorth_c))
  obtain ⟨hr1, hc1, hcm⟩ := (isCross_iff D (r.1, c)).mp hcross_c
  have hinv_kb := (crossing_iff_mem_inversionFinset_inv hred hkb.ne).mp
    ⟨(⟨r.1, hr1⟩, ⟨c, hc1⟩), hcm, by
      rw [hwest_c, (northPipe_eq_southPipe_of_isCross hcross_c).symm.trans hnorth_c, Sym2.eq_swap]⟩
  rw [min_eq_left hkb.le, max_eq_right hkb.le] at hinv_kb
  exact hnot hinv_kb

private def PhiStepInvSpec {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) : Prop :=
  let res := phiStepInv π kind k Q q
  res.1.IsReduced ∧
  res.1.wirePerm = Q.wirePerm ∧
  IsAligned π kind k res.1 res.2 ∧
  phiStep π kind k res.1 res.2 = (Q, q) ∧
  sigmaRegion π kind k Q q ⊂ sigmaRegion π kind k res.1 res.2

private lemma phiStepInv_spec_cond1 {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {Q : PipeDream n} (hred : Q.IsReduced)
    (hwπ : LeftWeakLE Q.wirePerm π) {q : ℕ × ℕ}
    (hq0 : (Q, q) ∈ partZero n π Q.wirePerm)
    (hk : match kind with
      | .A => k ∈ coverSetA Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)
      | .B => k ∈ coverSetB π Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)) :
    PhiStepInvSpec π kind k Q q := by
  dsimp only [PhiStepInvSpec]
  set res := phiStepInv π kind k Q q
  set a := westPipe Q q.1 q.2
  set b := southPipe Q q.1 q.2
  obtain ⟨hq_dp, hinv_ab⟩ := mem_partZero_iff.mp hq0
  obtain ⟨_, _, hq_bump⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hq_dp
  dsimp only at hq_bump
  have hab : a < b := (mem_inversionFinset_iff.mp hinv_ab).1
  have hco_ab : (a, b) ∈ coInversionSet Q.wirePerm⁻¹ :=
    inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
      (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_ab
  have hnot_sw : ¬ IsSwappable Q q := fun hsw ↦ by
    have h1 := (isSwappable_def Q q).mp hsw |>.2
    rw [min_eq_left hab.le, max_eq_right hab.le] at h1
    have h2 := (mem_inversionFinset_iff.mp h1).2
    have h3 := (mem_coInversionSet_iff.mp hco_ab).2
    dsimp only at h2 h3
    omega
  have hres : res = (Q, unslidePos Q q) := by
    dsimp only [res]; rw [phiStepInv_def]; dsimp only
    exact ite_eq_right (fun h ↦ hnot_sw h.1)
  have hbp := enterCol_lt_of_bump hq_bump
  have hbk : b < k := by
    cases kind with
    | A => exact (mem_coverSetA_iff.mp hk).1
    | B => exact ((mem_coverSetB_iff hab).mp hk).1
  have hco_ak : (a, k) ∈ coInversionSet Q.wirePerm⁻¹ := by
    cases kind with
    | A =>
      exact mem_coInversionSet_iff.mpr ⟨hab.trans hbk, (mem_coverSetA_iff.mp hk).2.1⟩
    | B =>
      have hinv_π : (a, k) ∈ inversionFinset (π * Q.wirePerm⁻¹) :=
        mem_inversionFinset_iff.mpr ⟨hab.trans hbk, ((mem_coverSetB_iff hab).mp hk).2.2⟩
      exact inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
        (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_π
  have hak_not_inv : (a, k) ∉ inversionFinset Q.wirePerm⁻¹ := fun h ↦ by
    have h1 := (mem_inversionFinset_iff.mp h).2
    have h2 := (mem_coInversionSet_iff.mp hco_ak).2
    dsimp only at h1 h2; omega
  have hni_ak := enterCol_lt_of_not_inv_of_isReduced hred (hab.trans hbk) hak_not_inv
  have hnw_q : IsNorthwestOfPipe Q k q := by
    rw [isNorthwestOfPipe_iff]
    exact ⟨hbp.1.trans hni_ak.1.le,
      (by rw [hbp.2.2.1]; exact (hni_ak.2 q.1 hbp.1).le)⟩
  have hnw_p : IsNorthwestOfPipe Q k (unslidePos Q q) :=
    isNorthwestOfPipe_unslidePos_of_bump hred hq_bump hnw_q hbk (hab.trans hbk).ne
  have hsl_p : IsSlidable Q (unslidePos Q q) := isSlidable_unslidePos hq_bump
  have hsl_p' := (isSlidable_def Q (unslidePos Q q)).mp hsl_p
  have hwp : westPipe Q (unslidePos Q q).1 (unslidePos Q q).2 = b := by
    have hs := southPipe_slidePos hsl_p
    rw [slidePos_unslidePos hq_bump] at hs
    exact hs.symm
  have hal_p : IsAligned π kind k Q (unslidePos Q q) := by
    refine (isAligned_def π kind k Q (unslidePos Q q)).mpr ⟨hsl_p'.1, hnw_p, ?_⟩
    rw [hwp]
    cases kind with
    | A =>
      exact mem_inversionFinset_iff.mpr ⟨hbk, (mem_coverSetA_iff.mp hk).2.2⟩
    | B =>
      refine ⟨mem_coInversionSet_iff.mpr ⟨hbk, ((mem_coverSetB_iff hab).mp hk).2.1⟩, ?_⟩
      rw [unslidePos_fst]
      have hlt_q_k : q.1 < ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k :=
        lt_of_le_of_lt hbp.1 (mem_coInversionSet_iff.mp hco_ak).2
      have hinv_π : (q.1, ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset π := by
        refine mem_inversionFinset_iff.mpr ⟨hlt_q_k, ?_⟩
        have hlt_a_k := (mem_coInversionSet_iff.mp hco_ak).2
        have hpi_ka := ((mem_coverSetB_iff hab).mp hk).2.2
        dsimp only at hlt_a_k hpi_ka
        rcases lt_or_eq_of_le hbp.1 with hlt_qa | heq_qa
        · by_contra! hle
          have hne_qk : (π : Equiv.Perm ℕ) q.1 ≠
              (π : Equiv.Perm ℕ) (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :=
            (π : Equiv.Perm ℕ).injective.ne hlt_q_k.ne
          have hpat : (π : Equiv.Perm ℕ) q.1 <
              (π : Equiv.Perm ℕ) (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :=
            lt_of_le_of_ne hle hne_qk
          exact (avoids132_def π).mp ((isDominant_iff_avoids132 π).mp hπ) q.1
            (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
            (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) hlt_qa hlt_a_k ⟨hpat, hpi_ka⟩
        · rwa [heq_qa]
      exact ((lt_lehmerCode_inv_tfae (w := Q.wirePerm) hπ q.1 k).out 4 1).mp
        (by simpa using hinv_π)
  have hfwd : phiStep π kind k Q (unslidePos Q q) = (Q, q) := by
    rw [phiStep_def, slidePos_unslidePos hq_bump, ite_eq_right (fun h ↦ hnot_sw h.1)]
  have hsig : sigmaRegion π kind k Q q ⊂ sigmaRegion π kind k res.1 res.2 := by
    have hsp := phiStep_props hπ hπn hred hwπ hal_p
    rw [hfwd] at hsp
    rw [hres]
    exact hsp.2.2.2.2.1
  rw [hres] at hsig ⊢
  exact ⟨hred, rfl, hal_p, hfwd, hsig⟩

private lemma phiStepInv_spec_cond2 {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {Q : PipeDream n} (hred : Q.IsReduced)
    (hwπ : LeftWeakLE Q.wirePerm π) {q : ℕ × ℕ} (hal_q : IsAligned π kind k Q q)
    (hne_bk : southPipe Q q.1 q.2 ≠ k) :
    PhiStepInvSpec π kind k Q q := by
  dsimp only [PhiStepInvSpec]
  set res := phiStepInv π kind k Q q
  have hal_qu := (isAligned_def π kind k Q q).mp hal_q
  have hal_qn := (isNorthwestOfPipe_iff Q k q).mp hal_qu.2.1
  set a := westPipe Q q.1 q.2
  set b := southPipe Q q.1 q.2
  have hak : a < k := isAligned_lt_pipe hal_q
  by_cases hbr : IsSwappable Q q ∧ IsNorthwestOfPipe (swapPD Q q) k (swapTarget Q q) ∧
      PairKind.casesOn (motive := fun _ ↦ Prop) kind True ((swapTarget Q q).1 < lehmerCode π⁻¹
        ((π : Equiv.Perm ℕ) ((((swapPD Q q).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))
  · set P := swapPD Q q
    set p := swapTarget Q q
    have hsp := swapPD_spec hred hbr.1
    have hres : res = (P, unslidePos P p) := by
      dsimp only [res]; rw [phiStepInv_def]; dsimp only
      exact ite_eq_left (by cases kind <;> exact hbr)
    have hp_bump : ¬ isCross P p := not_isCross_swapTarget_swapPD hred hbr.1
    have hnw_p' : IsNorthwestOfPipe P k (unslidePos P p) :=
      isNorthwestOfPipe_unslidePos_of_bump hsp.2.2.2.2.1 hp_bump hbr.2.1
        (hsp.2.2.2.2.2.2.1.symm ▸ hak) (hsp.2.2.2.2.2.1.symm ▸ hne_bk)
    have hsl_p' : IsSlidable P (unslidePos P p) := isSlidable_unslidePos hp_bump
    have hsl_p'' := (isSlidable_def P (unslidePos P p)).mp hsl_p'
    have hwp' : westPipe P (unslidePos P p).1 (unslidePos P p).2 = a := by
      have hs := southPipe_slidePos hsl_p'
      rw [slidePos_unslidePos hp_bump, hsp.2.2.2.2.2.2.1] at hs
      exact hs.symm
    have hal_p' : IsAligned π kind k P (unslidePos P p) := by
      refine (isAligned_def π kind k P (unslidePos P p)).mpr ⟨hsl_p''.1, hnw_p', ?_⟩
      rw [hwp', hsp.2.2.2.1]
      cases kind with
      | A => exact hal_qu.2.2
      | B => exact ⟨hal_qu.2.2.1, by rw [unslidePos_fst]; exact hsp.2.2.2.1 ▸ hbr.2.2⟩
    have hfwd : phiStep π kind k P (unslidePos P p) = (Q, q) := by
      dsimp only [P, p]
      rw [phiStep_def, slidePos_unslidePos hp_bump]
      dsimp only
      rw [swapPD_swapPD hred hbr.1, swapTarget_swapPD hred hbr.1,
        ite_eq_left ⟨isSwappable_swapPD hred hbr.1, hal_q⟩]
    have hsig : sigmaRegion π kind k Q q ⊂ sigmaRegion π kind k P (unslidePos P p) := by
      have hstep := phiStep_props hπ hπn hsp.2.2.2.2.1 (hsp.2.2.2.1 ▸ hwπ) hal_p'
      rw [hfwd] at hstep
      exact hstep.2.2.2.2.1
    rw [hres]
    exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.1, hal_p', hfwd, hsig⟩
  · have hres : res = (Q, unslidePos Q q) := by
      dsimp only [res]; rw [phiStepInv_def]; dsimp only
      exact ite_eq_right (by cases kind <;> exact hbr)
    have hbk : b < k := by
      by_contra! hkb_le
      have hkb : k < b := lt_of_le_of_ne hkb_le hne_bk.symm
      have hinv_kb : (k, b) ∈ inversionFinset Q.wirePerm⁻¹ :=
        crossing_of_southPipe_gt hred hal_qu.1 hal_qu.2.1 hkb hak.ne
      by_cases hsw : IsSwappable Q q
      · have hsp := swapPD_spec hred hsw
        set P := swapPD Q q
        set p := swapTarget Q q
        have hba : b < a := by
          rcases hsp.2.2.2.2.2.2.2 with ⟨hab, hpqr, _⟩ | ⟨hba, _⟩
          · exfalso
            have hnw_p : IsNorthwestOfPipe P k p := by
              rw [isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.ne' hne_bk.symm]
              have hsp_ab := crossingPos_spec_of_lt hred hab (by
                have := (isSwappable_def Q q).mp hsw |>.2
                rwa [min_eq_left hab.le, max_eq_right hab.le] at this)
              rw [← swapTarget_def Q q] at hsp_ab
              have hsp_kb := crossingPos_spec_of_lt hred hkb hinv_kb
              have hqk_le : (crossingPos Q k b).1 ≤ q.1 := by
                by_contra! hgt
                have h1 := hsp_kb.2.2.2.2.2.2.2.2.1 q.1 hgt.le
                have hbp := enterCol_lt_of_bump hal_qu.1
                have h2 := hal_qn.2
                have h3 : q.2 = exitCol Q b q.1 := hbp.2.2.2.1
                have h5 : enterCol Q k q.1 < enterCol Q b q.1 := h1
                have h6 : q.1 < ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := hbp.2.1
                have hne_c : q.2 ≠ enterCol Q k q.1 := fun h ↦ by
                  have hn1 := northPipe_enterCol hal_qn.1
                  rw [← h, northPipe_eq_westPipe_of_not_isCross hal_qu.1] at hn1
                  exact hak.ne hn1
                have hle_rc : q.2 < enterCol Q k q.1 := lt_of_le_of_ne hal_qn.2 hne_c
                have hcross_k : isCross Q (q.1, enterCol Q k q.1) := by
                  have hc_eq : enterCol Q k q.1 = (enterCol Q k q.1 - 1) + 1 := by omega
                  have hw_c : westPipe Q q.1 (enterCol Q k q.1) = b := by
                    rw [hc_eq, westPipe_succ]
                    exact eastPipe_eq_of_between_exitCol_enterCol h6 (by omega) (by omega)
                  have hn_c : northPipe Q q.1 (enterCol Q k q.1) = k :=
                    northPipe_enterCol hal_qn.1
                  by_contra hnot
                  exact hkb.ne' (hw_c.symm.trans
                    ((northPipe_eq_westPipe_of_not_isCross hnot).symm.trans hn_c))
                have hsym_k : s(westPipe Q q.1 (enterCol Q k q.1),
                    southPipe Q q.1 (enterCol Q k q.1)) = s(k, b) := by
                  have hc_eq : enterCol Q k q.1 = (enterCol Q k q.1 - 1) + 1 := by omega
                  have hw_c : westPipe Q q.1 (enterCol Q k q.1) = b := by
                    rw [hc_eq, westPipe_succ]
                    exact eastPipe_eq_of_between_exitCol_enterCol h6 (by omega) (by omega)
                  have hs_c : southPipe Q q.1 (enterCol Q k q.1) = k :=
                    (northPipe_eq_southPipe_of_isCross hcross_k).symm.trans
                      (northPipe_enterCol hal_qn.1)
                  rw [hw_c, hs_c, Sym2.eq_swap]
                have hpos := eq_crossingPos_of_isReduced hred hcross_k hsym_k
                have hq_fst : q.1 = (crossingPos Q k b).1 := (Prod.ext_iff.mp hpos).1
                omega
              have hp_le_b : p.1 ≤ ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := hsp_ab.2.2.1
              have hp_le_k : p.1 ≤ ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k :=
                hp_le_b.trans hsp_kb.1.le
              have hent_bk := hsp_kb.2.2.2.2.2.2.2.2.2 p.1 (lt_of_le_of_lt hqk_le hpqr) hp_le_b
              have hent_ab := hsp_ab.2.2.2.2.2.2.2.2.1 p.1 le_rfl
              rw [isNorthwestOfPipe_iff]
              exact ⟨hp_le_k, by rw [hsp_ab.2.2.2.1]; exact (hent_ab.trans hent_bk).le⟩
            apply hbr
            refine ⟨hsw, hnw_p, ?_⟩
            cases kind with
            | A => trivial
            | B =>
              by_contra! hcut
              rw [hsp.2.2.2.1] at hcut
              have hbp_p := enterCol_lt_of_bump (not_isCross_swapTarget_swapPD hred hsw)
              have hp_b : p.1 ≤ ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
                dsimp only [P, p, b]
                rw [← hsp.2.2.2.1, ← hsp.2.2.2.2.2.1]; exact hbp_p.1
              have hinv_π_bk : (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b,
                  ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset π := by
                have h1 := (mem_inversionFinset_iff.mp hinv_kb).2
                have hinv_w : (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b,
                    ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈
                    inversionFinset Q.wirePerm := by
                  rw [mem_inversionFinset_iff, perm_apply_inv_self₇, perm_apply_inv_self₇]
                  exact ⟨h1, hkb⟩
                exact leftWeakLE_iff_inversionFinset_subset.mp hwπ hinv_w
              have hlt_cut := ((lt_lehmerCode_inv_tfae (w := Q.wirePerm) hπ
                (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b) k).out 4 1).mp
                (by simpa using hinv_π_bk)
              omega
          · exact hba
        omega
      · have hco_ab : (a, b) ∈ coInversionSet Q.wirePerm⁻¹ := by
          have hab' : a < b := by
            rcases lt_or_gt_of_ne (westPipe_ne_southPipe Q q.1 q.2) with h | h
            · exact h
            · exact absurd ((isSwappable_iff_order hred q).mpr ⟨hal_qu.1, Or.inl h⟩) hsw
          exact (mem_inversionFinset_or_coInversionSet Q.wirePerm⁻¹ hab').resolve_left fun hinv ↦
            hsw ((isSwappable_def Q q).mpr ⟨hal_qu.1, by
              rwa [min_eq_left hab'.le, max_eq_right hab'.le]⟩)
        have h1 := (mem_coInversionSet_iff.mp hco_ab).2
        have h2 := (mem_inversionFinset_iff.mp hinv_kb).2
        dsimp only at h1 h2
        cases kind with
        | A =>
          have h3 := (mem_inversionFinset_iff.mp hal_qu.2.2).2
          dsimp only at h3; omega
        | B =>
          have hco_kb : (k, b) ∈ coInversionSet (π * Q.wirePerm⁻¹) :=
            inversionFinset_subset_iff_inv_inversionFinset_subset_coInversionSet.mp
              (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_kb
          have h3 := (mem_coInversionSet_iff.mp hal_qu.2.2.1).2
          have h4 := (mem_coInversionSet_iff.mp hco_kb).2
          dsimp only at h3 h4
          exact (avoids132_def π).mp ((isDominant_iff_avoids132 π).mp hπ) _ _ _ h1 h2 ⟨h3, h4⟩
    have hnw_q' : IsNorthwestOfPipe Q k (unslidePos Q q) :=
      isNorthwestOfPipe_unslidePos_of_bump hred hal_qu.1 hal_qu.2.1 hbk hak.ne
    have hsl_q' : IsSlidable Q (unslidePos Q q) := isSlidable_unslidePos hal_qu.1
    have hsl_q'' := (isSlidable_def Q (unslidePos Q q)).mp hsl_q'
    have hwp : westPipe Q (unslidePos Q q).1 (unslidePos Q q).2 = b := by
      have hs := southPipe_slidePos hsl_q'
      rw [slidePos_unslidePos hal_qu.1] at hs
      exact hs.symm
    have hbk_cond : match kind with
        | .A => (b, k) ∈ inversionFinset Q.wirePerm⁻¹
        | .B => (b, k) ∈ coInversionSet (π * Q.wirePerm⁻¹) ∧
            q.1 < lehmerCode π⁻¹
              ((π : Equiv.Perm ℕ) (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) := by
      by_cases hsw : IsSwappable Q q
      · have hsp := swapPD_spec hred hsw
        set P := swapPD Q q
        set p := swapTarget Q q
        have hab : a < b := by
          rcases hsp.2.2.2.2.2.2.2 with ⟨hab, _⟩ | ⟨hba, hqpr, _⟩
          · exact hab
          · exfalso
            have hlt_col := enterCol_lt_enterCol_of_nw_bump hred hal_qu.1 hal_qu.2.1 hak
            have hinv_ba : (b, a) ∈ inversionFinset Q.wirePerm⁻¹ := by
              have := (isSwappable_def Q q).mp hsw |>.2
              rwa [min_eq_right hba.le, max_eq_left hba.le] at this
            have hsp_ba := crossingPos_spec_of_lt hred hba hinv_ba
            dsimp only [a, b] at hsp_ba
            rw [crossingPos_symm, ← swapTarget_def Q q] at hsp_ba
            have hnw_p : IsNorthwestOfPipe P k p := by
              rw [isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.ne' hne_bk.symm,
                isNorthwestOfPipe_iff]
              refine ⟨hqpr.le.trans hal_qn.1, ?_⟩
              rw [hsp_ba.2.2.2.1]
              exact ((hsp_ba.2.2.2.2.2.2.2.2.1 p.1 le_rfl).trans (hlt_col p.1 hqpr.le)).le
            apply hbr
            refine ⟨hsw, hnw_p, ?_⟩
            cases kind with
            | A => trivial
            | B => dsimp only; rw [hsp.2.2.2.1]; exact hqpr.trans hal_qu.2.2.2
        have hinv_ab : (a, b) ∈ inversionFinset Q.wirePerm⁻¹ := by
          have := (isSwappable_def Q q).mp hsw |>.2
          rwa [min_eq_left hab.le, max_eq_right hab.le] at this
        have hsp_ab := crossingPos_spec_of_lt hred hab hinv_ab
        rw [← swapTarget_def Q q] at hsp_ab
        have hnw_p_of_co : (b, k) ∉ inversionFinset Q.wirePerm⁻¹ → IsNorthwestOfPipe P k p := by
          intro hnot_bk
          have hni := enterCol_lt_of_not_inv_of_isReduced hred hbk hnot_bk
          rw [isNorthwestOfPipe_swapPD_iff_of_ne hred hsw hak.ne' hne_bk.symm,
            isNorthwestOfPipe_iff]
          exact ⟨hsp_ab.2.2.1.trans hni.1.le, by
            rw [hsp_ab.2.2.2.1]
            exact ((hsp_ab.2.2.2.2.2.2.2.2.1 p.1 le_rfl).trans (hni.2 p.1 hsp_ab.2.2.1)).le⟩
        cases kind with
        | A =>
          by_contra hnot_bk
          exact hbr ⟨hsw, hnw_p_of_co hnot_bk, trivial⟩
        | B =>
          refine ⟨?_, hal_qu.2.2.2⟩
          by_contra hnot_co
          have hinv_π_bk : (b, k) ∈ inversionFinset (π * Q.wirePerm⁻¹) :=
            (mem_inversionFinset_or_coInversionSet (π * Q.wirePerm⁻¹) hbk).resolve_right hnot_co
          have hco_w_bk : (b, k) ∈ coInversionSet Q.wirePerm⁻¹ :=
            inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
              (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_π_bk
          have hnot_inv_bk : (b, k) ∉ inversionFinset Q.wirePerm⁻¹ := fun h ↦ by
            have h1 := (mem_inversionFinset_iff.mp h).2
            have h2 := (mem_coInversionSet_iff.mp hco_w_bk).2
            dsimp only at h1 h2; omega
          have hnw_p := hnw_p_of_co hnot_inv_bk
          have hinv_π_bk' : (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b,
              ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) ∈ inversionFinset π := by
            rw [mem_inversionFinset_iff]
            exact ⟨(mem_coInversionSet_iff.mp hco_w_bk).2, (mem_inversionFinset_iff.mp hinv_π_bk).2⟩
          have hlt_cut := ((lt_lehmerCode_inv_tfae (w := Q.wirePerm) hπ
            (((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b) k).out 4 1).mp
            (by simpa using hinv_π_bk')
          apply hbr
          refine ⟨hsw, hnw_p, ?_⟩
          rw [hsp.2.2.2.1]
          exact lt_of_le_of_lt hsp_ab.2.2.1 hlt_cut
      · have hab : a < b := by
          rcases lt_or_gt_of_ne (westPipe_ne_southPipe Q q.1 q.2) with h | h
          · exact h
          · exact absurd ((isSwappable_iff_order hred q).mpr ⟨hal_qu.1, Or.inl h⟩) hsw
        have hco_ab : (a, b) ∈ coInversionSet Q.wirePerm⁻¹ :=
          (mem_inversionFinset_or_coInversionSet Q.wirePerm⁻¹ hab).resolve_left fun hinv ↦
            hsw ((isSwappable_def Q q).mpr ⟨hal_qu.1, by
              rwa [min_eq_left hab.le, max_eq_right hab.le]⟩)
        cases kind with
        | A =>
          refine (mem_inversionFinset_or_coInversionSet Q.wirePerm⁻¹ hbk).resolve_right fun hco ↦ ?_
          have h1 := (mem_coInversionSet_iff.mp hco_ab).2
          have h2 := (mem_coInversionSet_iff.mp hco).2
          have h3 := (mem_inversionFinset_iff.mp hal_qu.2.2).2
          dsimp only at h1 h2 h3; omega
        | B =>
          refine ⟨(mem_inversionFinset_or_coInversionSet (π * Q.wirePerm⁻¹) hbk).resolve_left
            fun hinv ↦ ?_, hal_qu.2.2.2⟩
          have hco_bk : (b, k) ∈ coInversionSet Q.wirePerm⁻¹ :=
            inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
              (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv
          have h1 := (mem_coInversionSet_iff.mp hco_ab).2
          have h2 := (mem_coInversionSet_iff.mp hco_bk).2
          have h3 := (mem_coInversionSet_iff.mp hal_qu.2.2.1).2
          have h4 := (mem_inversionFinset_iff.mp hinv).2
          dsimp only at h1 h2 h3 h4
          exact (avoids132_def π).mp ((isDominant_iff_avoids132 π).mp hπ) _ _ _ h1 h2 ⟨h3, h4⟩
    have hal_q' : IsAligned π kind k Q (unslidePos Q q) := by
      refine (isAligned_def π kind k Q (unslidePos Q q)).mpr ⟨hsl_q''.1, hnw_q', ?_⟩
      rw [hwp]
      cases kind with
      | A => exact hbk_cond
      | B => dsimp only; exact ⟨hbk_cond.1, by rw [unslidePos_fst]; exact hbk_cond.2⟩
    have hfwd : phiStep π kind k Q (unslidePos Q q) = (Q, q) := by
      rw [phiStep_def, slidePos_unslidePos hal_qu.1, ite_eq_right]
      intro ⟨hsw, hal'⟩
      have hal'' := (isAligned_def π kind k (swapPD Q q) (swapTarget Q q)).mp hal'
      apply hbr
      refine ⟨hsw, hal''.2.1, ?_⟩
      cases kind with
      | A => trivial
      | B => dsimp only; exact hal''.2.2.2
    have hsig : sigmaRegion π kind k Q q ⊂ sigmaRegion π kind k Q (unslidePos Q q) := by
      have hstep := phiStep_props hπ hπn hred hwπ hal_q'
      rw [hfwd] at hstep
      exact hstep.2.2.2.2.1
    rw [hres]
    exact ⟨hred, rfl, hal_q', hfwd, hsig⟩

theorem phiStepInv_spec {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {Q : PipeDream n} (hred : Q.IsReduced)
    (hwπ : LeftWeakLE Q.wirePerm π) {q : ℕ × ℕ}
    (hcond : ((Q, q) ∈ partZero n π Q.wirePerm ∧
      match kind with
      | .A => k ∈ coverSetA Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)
      | .B => k ∈ coverSetB π Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)) ∨
      (IsAligned π kind k Q q ∧ southPipe Q q.1 q.2 ≠ k)) :
    let res := phiStepInv π kind k Q q
    res.1.IsReduced ∧
    res.1.wirePerm = Q.wirePerm ∧
    IsAligned π kind k res.1 res.2 ∧
    phiStep π kind k res.1 res.2 = (Q, q) ∧
    sigmaRegion π kind k Q q ⊂ sigmaRegion π kind k res.1 res.2 := by
  rcases hcond with ⟨hq0, hk⟩ | ⟨hal, hne⟩
  · exact phiStepInv_spec_cond1 hπ hπn hred hwπ hq0 hk
  · exact phiStepInv_spec_cond2 hπ hπn hred hwπ hal hne

theorem phiStep_eq_imp_eq_phiStepInv {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    {kind : PairKind} {Q : PipeDream n} (hred : Q.IsReduced) {q : ℕ × ℕ}
    (_hq_bump : ¬ isCross Q q)
    (huniq_guard : ¬ IsSwappable Q q ∨
      ¬ (IsNorthwestOfPipe (swapPD Q q) k (swapTarget Q q) ∧
        match kind with
        | .A => True
        | .B => (swapTarget Q q).1 < lehmerCode π⁻¹
            ((π : Equiv.Perm ℕ) ((((swapPD Q q).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k))) ∨
      IsAligned π kind k Q q)
    {P : PipeDream n} {p : ℕ × ℕ} (hred_p : P.IsReduced)
    (hal_p : IsAligned π kind k P p) (heq : phiStep π kind k P p = (Q, q)) :
    (P, p) = phiStepInv π kind k Q q := by
  have hal_pu := (isAligned_def π kind k P p).mp hal_p
  have hsl_p := isAligned_isSlidable hπ hal_p
  set p' := slidePos P p
  rw [phiStep_def] at heq
  by_cases hbr : IsSwappable P p' ∧ IsAligned π kind k (swapPD P p') (swapTarget P p')
  · rw [ite_eq_left hbr] at heq
    have hq_eq : Q = swapPD P p' := (congrArg Prod.fst heq).symm
    have hq_pos : q = swapTarget P p' := (congrArg Prod.snd heq).symm
    have hsw_q : IsSwappable Q q := by
      rw [hq_eq, hq_pos]; exact isSwappable_swapPD hred_p hbr.1
    have hP_eq : P = swapPD Q q := by
      rw [hq_eq, hq_pos, swapPD_swapPD hred_p hbr.1]
    have hp'_eq : p' = swapTarget Q q := by
      rw [hq_eq, hq_pos, swapTarget_swapPD hred_p hbr.1]
    have hp'_al_nw : IsNorthwestOfPipe (swapPD Q q) k (swapTarget Q q) := by
      rw [← hP_eq, ← hp'_eq]
      have hnw' := isNorthwestOfPipe_lt_inv_of_bump hal_pu.1 hal_pu.2.1 (isAligned_lt_pipe hal_p).ne
      exact (isNorthwestOfPipe_iff P k p').mpr ⟨by rw [slidePos_fst]; exact hnw'.1.le,
        by rw [slidePos_fst]; exact (slidePos_snd_lt hsl_p).le.trans hnw'.2.1.le⟩
    have hp'_cut : PairKind.casesOn (motive := fun _ ↦ Prop) kind True
        ((swapTarget Q q).1 < lehmerCode π⁻¹
          ((π : Equiv.Perm ℕ) ((((swapPD Q q).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k))) := by
      cases kind with
      | A => trivial
      | B =>
        dsimp only
        rw [← hP_eq, ← hp'_eq, slidePos_fst]
        exact hal_pu.2.2.2
    rw [phiStepInv_def]
    dsimp only
    rw [ite_eq_left ⟨hsw_q, hp'_al_nw, by cases kind <;> exact hp'_cut⟩]
    exact Prod.ext hP_eq (by rw [← hP_eq, ← hp'_eq, unslidePos_slidePos hsl_p])
  · rw [ite_eq_right hbr] at heq
    have hP_eq : P = Q := congrArg Prod.fst heq
    have hq_pos : q = slidePos P p := (congrArg Prod.snd heq).symm
    have hp_eq : p = unslidePos Q q := by
      rw [hq_pos, ← hP_eq, unslidePos_slidePos hsl_p]
    have hnot_case1 : ¬ (IsSwappable Q q ∧ IsNorthwestOfPipe (swapPD Q q) k (swapTarget Q q) ∧
        PairKind.casesOn (motive := fun _ ↦ Prop) kind True
          ((swapTarget Q q).1 < lehmerCode π⁻¹
            ((π : Equiv.Perm ℕ) ((((swapPD Q q).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))) := by
      rintro ⟨hsw_q, hnw_s, hcut_s⟩
      rcases huniq_guard with hnot_sw | hnot_s | hal_q
      · exact hnot_sw hsw_q
      · exact hnot_s ⟨hnw_s, by cases kind <;> exact hcut_s⟩
      · have hal_q' := (isAligned_def π kind k Q p).mp (hP_eq ▸ hal_p)
        have hsp_q := swapPD_spec hred hsw_q
        have hwp : westPipe Q p.1 p.2 = southPipe Q q.1 q.2 := by
          have hs := southPipe_slidePos (hP_eq ▸ hsl_p)
          have hq_pos' : q = slidePos Q p := hP_eq ▸ hq_pos
          rw [← hq_pos'] at hs
          exact hs.symm
        have hal_swap : IsAligned π kind k (swapPD Q q) (swapTarget Q q) := by
          refine (isAligned_def π kind k _ _).mpr
            ⟨not_isCross_swapTarget_swapPD hred hsw_q, hnw_s, ?_⟩
          rw [hsp_q.2.2.2.2.2.1, ← hwp, hsp_q.2.2.2.1]
          cases kind with
          | A => exact hal_q'.2.2
          | B =>
            dsimp only
            exact ⟨hal_q'.2.2.1, by rw [← hsp_q.2.2.2.1]; exact hcut_s⟩
        apply hbr
        have hq_pos' : q = slidePos P p := hq_pos
        dsimp only [p']
        rw [← hq_pos', hP_eq]
        exact ⟨hsw_q, hal_swap⟩
    rw [phiStepInv_def]
    dsimp only
    rw [ite_eq_right (by cases kind <;> exact hnot_case1), hP_eq, hp_eq]

/-- Lemma (`lem:Phi_A/B inverse`): under Condition 1 or Condition 2, there is a unique
`(kind, k)`-aligned reduced pair `(P, p)` with `phiStep π kind k P p = (Q, q)`. -/
theorem phiStep_inv_existsUnique {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {Q : PipeDream n} (hred : Q.IsReduced)
    (hwπ : LeftWeakLE Q.wirePerm π) {q : ℕ × ℕ}
    (hcond : ((Q, q) ∈ partZero n π Q.wirePerm ∧
      match kind with
      | .A => k ∈ coverSetA Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)
      | .B => k ∈ coverSetB π Q.wirePerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2)) ∨
      (IsAligned π kind k Q q ∧ southPipe Q q.1 q.2 ≠ k)) :
    ∃! x : PipeDream n × (ℕ × ℕ),
      x.1.IsReduced ∧ IsAligned π kind k x.1 x.2 ∧ phiStep π kind k x.1 x.2 = (Q, q) := by
  have hsp := phiStepInv_spec hπ hπn hred hwπ hcond
  have hbump : ¬ isCross Q q := by
    rcases hcond with ⟨hq0, _⟩ | ⟨hal, _⟩
    · exact ((mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0).1).2.2
    · exact ((isAligned_def π kind k Q q).mp hal).1
  have hguard : ¬ IsSwappable Q q ∨
      ¬ (IsNorthwestOfPipe (swapPD Q q) k (swapTarget Q q) ∧
        PairKind.casesOn (motive := fun _ ↦ Prop) kind True
          ((swapTarget Q q).1 < lehmerCode π⁻¹
            ((π : Equiv.Perm ℕ) ((((swapPD Q q).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)))) ∨
      IsAligned π kind k Q q := by
    rcases hcond with ⟨hq0, _⟩ | ⟨hal, _⟩
    · left
      have hinv := (mem_partZero_iff.mp hq0).2
      have hco := inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
        (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv
      have hab := (mem_inversionFinset_iff.mp hinv).1
      intro hsw
      have h1 := (isSwappable_def Q q).mp hsw |>.2
      rw [min_eq_left hab.le, max_eq_right hab.le] at h1
      have h2 := (mem_inversionFinset_iff.mp h1).2
      have h3 := (mem_coInversionSet_iff.mp hco).2
      dsimp only at h2 h3; omega
    · exact Or.inr (Or.inr hal)
  refine ⟨phiStepInv π kind k Q q, ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.1⟩, ?_⟩
  rintro ⟨P, p⟩ ⟨hred_p, hal_p, heq⟩
  refine phiStep_eq_imp_eq_phiStepInv hπ hred hbump ?_ hred_p hal_p heq
  cases kind <;> exact hguard

end InverseStepLemma

section FiberBijection

/-- Iterated backward application of `phiStepInv` starting from `(Q₀, q₀) = phiZeroInv w Q`. -/
noncomputable def phiInvSeq {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) : ℕ → PipeDream n × (ℕ × ℕ)
  | 0 => (Q, q)
  | m + 1 =>
    let cur := phiInvSeq π kind k Q q m
    phiStepInv π kind k cur.1 cur.2

@[simp]
theorem phiInvSeq_zero {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) : phiInvSeq π kind k Q q 0 = (Q, q) := by rw [phiInvSeq]

@[simp]
theorem phiInvSeq_succ {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ)
    (Q : PipeDream n) (q : ℕ × ℕ) (m : ℕ) :
    phiInvSeq π kind k Q q (m + 1) =
      phiStepInv π kind k (phiInvSeq π kind k Q q m).1 (phiInvSeq π kind k Q q m).2 := by
  rw [phiInvSeq]

private lemma sigmaRegion_subset_range {n k : ℕ} {π : SymmInf} {kind : PairKind}
    {D : PipeDream n} {p : ℕ × ℕ} (hwn : D.wirePerm ∈ symmSubgroup n) (hk : k < n) :
    sigmaRegion π kind k D p ⊆ Finset.range n ×ˢ Finset.range n := by
  intro x hx
  rw [mem_sigmaRegion_iff] at hx
  have hnw := (isNorthwestOfPipe_iff D k x).mp hx.2.1
  have hlt_r := lt_of_le_of_lt hnw.1 (apply_lt_of_mem_symmSubgroup (inv_mem hwn) hk)
  have hant := enterCol_antitone D (Nat.zero_le x.1) hnw.1
  rw [enterCol_zero] at hant
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt_r,
    Finset.mem_range.mpr (lt_of_le_of_lt (hnw.2.trans hant) hk)⟩

private lemma phiInvSeq_terminates {n k : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {kind : PairKind} {Q₀ : PipeDream n}
    {q₀ : ℕ × ℕ} (hq0 : (Q₀, q₀) ∈ partZero n π w)
    (hk : match kind with
      | .A => k ∈ coverSetA w (westPipe Q₀ q₀.1 q₀.2) (southPipe Q₀ q₀.1 q₀.2)
      | .B => k ∈ coverSetB π w (westPipe Q₀ q₀.1 q₀.2) (southPipe Q₀ q₀.1 q₀.2)) :
    ∃ m ≥ 1,
      let res := phiInvSeq π kind k Q₀ q₀ m
      res.1.IsReduced ∧
      res.1.wirePerm = w ∧
      IsAligned π kind k res.1 res.2 ∧
      southPipe res.1 res.2.1 res.2.2 = k ∧
      (∀ i, 1 ≤ i → i ≤ m →
        let ci := phiInvSeq π kind k Q₀ q₀ i
        ci.1.IsReduced ∧ ci.1.wirePerm = w ∧ IsAligned π kind k ci.1 ci.2 ∧
        phiStep π kind k ci.1 ci.2 = phiInvSeq π kind k Q₀ q₀ (i - 1)) ∧
      phiSeq π kind k res.1 res.2 m = (Q₀, q₀) ∧
      (∀ j < m, IsAligned π kind k (phiSeq π kind k res.1 res.2 j).1
        (phiSeq π kind k res.1 res.2 j).2) ∧
      (∀ i, 1 ≤ i → i < m → southPipe (phiInvSeq π kind k Q₀ q₀ i).1
        (phiInvSeq π kind k Q₀ q₀ i).2.1 (phiInvSeq π kind k Q₀ q₀ i).2.2 ≠ k) := by
  classical
  obtain ⟨hpd0, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0).1
  rcases mem_reducedPipeDreams_iff.mp hpd0 with ⟨hred0, hperm0⟩
  have hwn : w ∈ symmSubgroup n := hperm0 ▸ Q₀.wirePerm_mem_symmSubgroup
  have hk_lt : k < n := by
    have ha_lt : westPipe Q₀ q₀.1 q₀.2 < n := by
      have hu := isDominatedPos_lt_upper hπn
        ((mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0).1).2.1
      dsimp only at hu
      exact (westPipe_lt_iff Q₀ q₀.1 q₀.2).mpr (by omega)
    have hb_lt : southPipe Q₀ q₀.1 q₀.2 < n := by
      have hu := isDominatedPos_lt_upper hπn
        ((mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0).1).2.1
      exact (southPipe_lt_iff Q₀ q₀.1 q₀.2).mpr hu
    cases kind with
    | A => exact lt_of_mem_coverSetA hwn hb_lt hk
    | B =>
      have hab := (mem_inversionFinset_iff.mp (mem_partZero_iff.mp hq0).2).1
      exact lt_of_mem_coverSetB hπn hwn hab ha_lt hk
  have hk' : PairKind.casesOn (motive := fun _ ↦ Prop) kind
      (k ∈ coverSetA Q₀.wirePerm (westPipe Q₀ q₀.1 q₀.2) (southPipe Q₀ q₀.1 q₀.2))
      (k ∈ coverSetB π Q₀.wirePerm (westPipe Q₀ q₀.1 q₀.2) (southPipe Q₀ q₀.1 q₀.2)) := by
    cases kind <;> dsimp only <;> rw [hperm0] <;> exact hk
  have hwπ0 : LeftWeakLE Q₀.wirePerm π := by rw [hperm0]; exact hwπ
  have hq0' : (Q₀, q₀) ∈ partZero n π Q₀.wirePerm := by rw [hperm0]; exact hq0
  have hstep1 := phiStepInv_spec hπ hπn hred0 hwπ0 (kind := kind)
    (Or.inl ⟨hq0', by cases kind <;> exact hk'⟩)
  have hreach : ∀ r : ℕ,
      (∀ i, 1 ≤ i → i < r → southPipe (phiInvSeq π kind k Q₀ q₀ i).1
        (phiInvSeq π kind k Q₀ q₀ i).2.1 (phiInvSeq π kind k Q₀ q₀ i).2.2 ≠ k) →
      1 ≤ r →
      let cr := phiInvSeq π kind k Q₀ q₀ r
      cr.1.IsReduced ∧ cr.1.wirePerm = w ∧ IsAligned π kind k cr.1 cr.2 ∧
      (∀ i, 1 ≤ i → i ≤ r →
        let ci := phiInvSeq π kind k Q₀ q₀ i
        ci.1.IsReduced ∧ ci.1.wirePerm = w ∧ IsAligned π kind k ci.1 ci.2 ∧
        phiStep π kind k ci.1 ci.2 = phiInvSeq π kind k Q₀ q₀ (i - 1)) ∧
      (sigmaRegion π kind k Q₀ q₀).card + r ≤ (sigmaRegion π kind k cr.1 cr.2).card := by
    intro r hne hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · refine ⟨hstep1.1, hstep1.2.1.trans hperm0, hstep1.2.2.1, fun i hi1 hir ↦ ?_, ?_⟩
        · have : i = 1 := by omega
          subst this; simpa using ⟨hstep1.1, hstep1.2.1.trans hperm0, hstep1.2.2.1, hstep1.2.2.2.1⟩
        · have hlt := Finset.card_lt_card hstep1.2.2.2.2
          rw [phiInvSeq_succ, phiInvSeq_zero]; dsimp only at hlt ⊢; omega
      · have ih' := ih (fun i hi1 hir ↦ hne i hi1 (by omega)) hr_pos
        set pr := phiInvSeq π kind k Q₀ q₀ r
        have hpr_ne : southPipe pr.1 pr.2.1 pr.2.2 ≠ k := hne r hr_pos (Nat.lt_succ_self r)
        have hstp := phiStepInv_spec hπ hπn ih'.1 (ih'.2.1 ▸ hwπ) (Or.inr ⟨ih'.2.2.1, hpr_ne⟩)
        refine ⟨hstp.1, hstp.2.1.trans ih'.2.1, hstp.2.2.1, fun i hi1 hir ↦ ?_, ?_⟩
        · rcases lt_or_eq_of_le hir with hlt | rfl
          · exact ih'.2.2.2.1 i hi1 (by omega)
          · exact ⟨hstp.1, hstp.2.1.trans ih'.2.1, hstp.2.2.1, by
              rw [Nat.add_sub_cancel, phiInvSeq_succ]; exact hstp.2.2.2.1⟩
        · have hlt := Finset.card_lt_card hstp.2.2.2.2
          have hcard := ih'.2.2.2.2
          rw [phiInvSeq_succ]; dsimp only [pr] at hcard hlt ⊢; omega
  have hex : ∃ m ≥ 1, southPipe (phiInvSeq π kind k Q₀ q₀ m).1
      (phiInvSeq π kind k Q₀ q₀ m).2.1 (phiInvSeq π kind k Q₀ q₀ m).2.2 = k := by
    by_contra! hno
    have hbig := hreach (n * n + 1) (fun i hi1 _ ↦ hno i hi1) (by omega)
    have hle := Finset.card_le_card (sigmaRegion_subset_range (π := π) (kind := kind)
      (hbig.2.1 ▸ hwn) hk_lt (D := (phiInvSeq π kind k Q₀ q₀ (n * n + 1)).1)
      (p := (phiInvSeq π kind k Q₀ q₀ (n * n + 1)).2))
    rw [Finset.card_product, Finset.card_range] at hle
    omega
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : ∀ i, 1 ≤ i → i < m → southPipe (phiInvSeq π kind k Q₀ q₀ i).1
      (phiInvSeq π kind k Q₀ q₀ i).2.1 (phiInvSeq π kind k Q₀ q₀ i).2.2 ≠ k :=
    fun i hi1 him heq ↦ Nat.find_min hex him ⟨hi1, heq⟩
  have hr := hreach m hm_lt hm_spec.1
  set res := phiInvSeq π kind k Q₀ q₀ m
  have hfwd_seq : ∀ j ≤ m, phiSeq π kind k res.1 res.2 j = phiInvSeq π kind k Q₀ q₀ (m - j) := by
    intro j hj
    induction j with
    | zero => rw [phiSeq_zero, Nat.sub_zero]
    | succ j ih =>
      rw [phiSeq_succ, ih (by omega)]
      have hm_sub : 1 ≤ m - j := by omega
      have hst := hr.2.2.2.1 (m - j) hm_sub (by omega)
      rw [hst.2.2.2, Nat.sub_add_eq]
  refine ⟨m, hm_spec.1, hr.1, hr.2.1, hr.2.2.1, hm_spec.2, hr.2.2.2.1,
    by simpa using hfwd_seq m le_rfl, fun j hj ↦ ?_, hm_lt⟩
  rw [hfwd_seq j hj.le]
  exact (hr.2.2.2.1 (m - j) (by omega) (by omega)).2.2.1

/-- Inverse image point `(P, p) ∈ Φ_*⁻¹(Q)` corresponding to `k ∈ *(w, t_{ab} w)`
(`prop:Phi_A/B bijection`). -/
noncomputable def phiABPreimage {n : ℕ} (π w : SymmInf) (kind : PairKind)
    (Q : PipeDream n) (k : ℕ) : PipeDream n × (ℕ × ℕ) :=
  let q0 := phiZeroInv w Q
  @dite _
    (∃ m ≥ 1, southPipe (phiInvSeq π kind k q0.1 q0.2 m).1
      (phiInvSeq π kind k q0.1 q0.2 m).2.1 (phiInvSeq π kind k q0.1 q0.2 m).2.2 = k)
    (Classical.propDecidable _)
    (fun h ↦
      let m := @Nat.find _ (fun _ ↦ Classical.propDecidable _) h
      let res := phiInvSeq π kind k q0.1 q0.2 m
      match kind with
      | .A => (swapPD res.1 res.2, swapTarget res.1 res.2)
      | .B => res)
    (fun _ ↦ q0)

theorem phiABPreimage_mem_and_apply {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) {kind : PairKind} {k : ℕ}
    (hk : let ab := bruhatCoverPair w Q.wirePerm
      match kind with
      | .A => k ∈ coverSetA w ab.1 ab.2
      | .B => k ∈ coverSetB π w ab.1 ab.2) :
    let x := phiABPreimage π w kind Q k
    match kind with
    | .A => x ∈ partA n π w ∧ phiA π x.1 x.2 = Q ∧ westPipe x.1 x.2.1 x.2.2 = k
    | .B => x ∈ partB n π w ∧ phiB π x.1 x.2 = Q ∧ southPipe x.1 x.2.1 x.2.2 = k := by
  have hq0 := phiZeroInv_mem_partZero hπ hπn hwπ hQ
  set q0 := phiZeroInv w Q
  have hfib := phiZero_fiber_labels hπn hwπ hq0.1 hq0.2
  have hq0_w : q0.1.wirePerm = w :=
    (mem_reducedPipeDreams_iff.mp
      ((mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0.1).1).1).2
  have hk' : PairKind.casesOn (motive := fun _ ↦ Prop) kind
      (k ∈ coverSetA w (westPipe q0.1 q0.2.1 q0.2.2) (southPipe q0.1 q0.2.1 q0.2.2))
      (k ∈ coverSetB π w (westPipe q0.1 q0.2.1 q0.2.2) (southPipe q0.1 q0.2.1 q0.2.2)) := by
    cases kind <;> dsimp only <;> rw [hfib.1, hfib.2.1] <;> exact hk
  have hterm := phiInvSeq_terminates hπ hπn hwπ hq0.1 (kind := kind)
    (by cases kind <;> exact hk')
  obtain ⟨hm_ge, hres_red, hres_w, hres_al, hres_sk, _, hseq_end, hseq_al, hm_min⟩ :=
    hterm.choose_spec
  set m := hterm.choose
  have hex : ∃ m ≥ 1, southPipe (phiInvSeq π kind k q0.1 q0.2 m).1
      (phiInvSeq π kind k q0.1 q0.2 m).2.1 (phiInvSeq π kind k q0.1 q0.2 m).2.2 = k :=
    ⟨m, hm_ge, hres_sk⟩
  have hm_eq : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex = m := by
    refine le_antisymm
      (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex m ⟨hm_ge, hres_sk⟩) ?_
    by_contra! hlt
    have hsp := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
    exact hm_min _ hsp.1 hlt hsp.2
  set res := phiInvSeq π kind k q0.1 q0.2 m
  have hnot_q0 : ¬ IsAligned π kind k q0.1 q0.2 := by
    intro hal0
    have hal0' := (isAligned_def π kind k q0.1 q0.2).mp hal0
    have hlt_ak := isAligned_lt_pipe hal0
    rw [hfib.1] at hlt_ak
    cases kind with
    | A =>
      have h1 := (mem_inversionFinset_iff.mp hal0'.2.2).2
      have h2 := (mem_coverSetA_iff.mp hk).2.1
      rw [hfib.1, hq0_w] at h1
      dsimp only at h1 h2; omega
    | B =>
      have h1 := (mem_coInversionSet_iff.mp hal0'.2.2.1).2
      have h2 := ((mem_coverSetB_iff hfib.2.2.1).mp hk).2.2
      rw [hfib.1, hq0_w] at h1
      simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply] at h1
      omega
  have hphiEnd_eq : phiEnd π kind k res.1 res.2 = q0 := by
    have hidx : phiTermIdx π kind k res.1 res.2 = m := by
      have hspec := phiTermIdx_spec hπ hπn hres_red (hres_w ▸ hwπ) hres_al
      rcases lt_trichotomy (phiTermIdx π kind k res.1 res.2) m with hlt | heq | hgt
      · exfalso
        have hal' := hseq_al (phiTermIdx π kind k res.1 res.2) hlt
        rw [← phiEnd_def] at hal'
        exact hspec.2.1 hal'
      · exact heq
      · exfalso
        apply hnot_q0
        have hal_m := hspec.2.2.1 m hgt
        rwa [hseq_end] at hal_m
    rw [phiEnd_def, hidx, hseq_end]
  have hx_eq : phiABPreimage π w kind Q k =
      PairKind.casesOn (motive := fun _ ↦ PipeDream n × (ℕ × ℕ)) kind
        (swapPD res.1 res.2, swapTarget res.1 res.2) res := by
    rw [phiABPreimage, dite_eq_left hex]
    dsimp only
    rw [hm_eq]
    cases kind <;> rfl
  have hres_al' := (isAligned_def π kind k res.1 res.2).mp hres_al
  cases kind with
  | A =>
    dsimp only at hx_eq ⊢
    rw [hx_eq]
    have hwk : westPipe res.1 res.2.1 res.2.2 < k := isAligned_lt_pipe hres_al
    have hsw_res : IsSwappable res.1 res.2 :=
      (isSwappable_def res.1 res.2).mpr ⟨hres_al'.1, by
        rw [hres_sk, min_eq_left hwk.le, max_eq_right hwk.le]; exact hres_al'.2.2⟩
    have hsp := swapPD_spec hres_red hsw_res
    set P := swapPD res.1 res.2
    set p := swapTarget res.1 res.2
    have hP_mem : (P, p) ∈ partA n π w := (mem_partA_iff_of_le hπ hπn hwπ).mpr
      ⟨mem_reducedPipeDreams_iff.mpr ⟨hsp.2.2.2.2.1, hsp.2.2.2.1.trans hres_w⟩,
        not_isCross_swapTarget_swapPD hres_red hsw_res,
        by rw [hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hres_sk]; exact hwk⟩
    have hP_w : westPipe P p.1 p.2 = k := by rw [hsp.2.2.2.2.2.1, hres_sk]
    have hphiA_eq : phiA π P p = Q := by
      rw [phiA_def, hP_w, swapPD_swapPD hres_red hsw_res, swapTarget_swapPD hres_red hsw_res,
        hphiEnd_eq, hq0.2]
    exact ⟨hP_mem, hphiA_eq, hP_w⟩
  | B =>
    dsimp only at hx_eq ⊢
    rw [hx_eq]
    have hwk : westPipe res.1 res.2.1 res.2.2 < k := isAligned_lt_pipe hres_al
    have hdom_res : IsDominatedPos res.1 π res.2 := by
      rw [isDominatedPos_def, hres_sk]
      exact hres_al'.2.2.2
    have hres_mem : res ∈ partB n π w := mem_partB_iff.mpr
      ⟨(mem_deltaPDPairs_iff_of_mem hπn).mpr
          ⟨mem_reducedPipeDreams_iff.mpr ⟨hres_red, hres_w⟩, hdom_res, hres_al'.1⟩,
        by rw [hres_sk]; have hco := hres_al'.2.2.1; rwa [hres_w] at hco⟩
    have hphiB_eq : phiB π res.1 res.2 = Q := by
      rw [phiB_def, hres_sk, hphiEnd_eq, hq0.2]
    exact ⟨hres_mem, hphiB_eq, hres_sk⟩

private lemma phiSeq_inv' {n k : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {kind : PairKind} {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ} :
    ∀ m : ℕ, (∀ j < m, IsAligned π kind k (phiSeq π kind k D p j).1
      (phiSeq π kind k D p j).2) →
      (phiSeq π kind k D p m).1.IsReduced ∧
      (phiSeq π kind k D p m).1.wirePerm = D.wirePerm := by
  intro m hm
  induction m with
  | zero => rw [phiSeq_zero]; exact ⟨hred, rfl⟩
  | succ m ih =>
    have ih' := ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hstep := phiStep_props hπ hπn ih'.1 (ih'.2 ▸ hwπ) (hm m (Nat.lt_succ_self m))
    rw [phiSeq_succ]
    exact ⟨hstep.1, hstep.2.1.trans ih'.2⟩

private lemma phi_chain_eq_phiInvSeq {n k : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {kind : PairKind}
    {y : PipeDream n × (ℕ × ℕ)} (hy_red : y.1.IsReduced) (hy_w : y.1.wirePerm = w)
    (hy_al : IsAligned π kind k y.1 y.2) {Q : PipeDream n} (hQ_cov : Q ∈ coversTarget n π w)
    (hQ_eq : phiZero (phiEnd π kind k y.1 y.2) = Q)
    (hk : let ab := bruhatCoverPair w Q.wirePerm
      match kind with
      | .A => k ∈ coverSetA w ab.1 ab.2
      | .B => k ∈ coverSetB π w ab.1 ab.2) :
    let m := phiTermIdx π kind k y.1 y.2
    let q0 := phiZeroInv w Q
    (∀ t ≤ m, phiSeq π kind k y.1 y.2 (m - t) = phiInvSeq π kind k q0.1 q0.2 t) ∧
    (∀ t, 1 ≤ t → t < m →
      southPipe (phiInvSeq π kind k q0.1 q0.2 t).1 (phiInvSeq π kind k q0.1 q0.2 t).2.1
        (phiInvSeq π kind k q0.1 q0.2 t).2.2 ≠ k) := by
  intro m q0
  have hq0 := phiZeroInv_mem_partZero hπ hπn hwπ hQ_cov
  have hfib := phiZero_fiber_labels hπn hwπ hq0.1 hq0.2
  have hq0_dp := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partZero_iff.mp hq0.1).1
  rcases mem_reducedPipeDreams_iff.mp hq0_dp.1 with ⟨hq0_red, hq0_w⟩
  have hterm := phiTermIdx_spec hπ hπn hy_red (hy_w ▸ hwπ) hy_al
  have hfin_mem : phiEnd π kind k y.1 y.2 ∈ partZero n π w := hy_w ▸ hterm.2.2.2.2.2
  have hfin_eq : phiEnd π kind k y.1 y.2 = q0 :=
    (phiZero_bijOn hπ hπn hwπ).injOn hfin_mem hq0.1 (hQ_eq.trans hq0.2.symm)
  have hchain : ∀ t ≤ m,
      phiSeq π kind k y.1 y.2 (m - t) = phiInvSeq π kind k q0.1 q0.2 t := by
    intro t ht
    induction t with
    | zero => simpa [phiInvSeq_zero, phiEnd_def] using hfin_eq
    | succ t ih =>
      have iht := ih (by omega)
      have htm : m - (t + 1) < m := by omega
      set z := phiSeq π kind k y.1 y.2 (m - (t + 1))
      have hz_al : IsAligned π kind k z.1 z.2 := hterm.2.2.1 (m - (t + 1)) htm
      have hz_inv := phiSeq_inv' hπ hπn hy_red (hy_w ▸ hwπ) (m - (t + 1))
        fun j hj ↦ hterm.2.2.1 j (lt_trans hj htm)
      have hz_step : phiStep π kind k z.1 z.2 = phiInvSeq π kind k q0.1 q0.2 t := by
        have hm_sub : m - t = (m - (t + 1)) + 1 := by omega
        rw [← iht, hm_sub, phiSeq_succ]
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [phiInvSeq_zero] at hz_step
        have hk0 : PairKind.casesOn (motive := fun _ ↦ Prop) kind
            (k ∈ coverSetA q0.1.wirePerm (westPipe q0.1 q0.2.1 q0.2.2)
              (southPipe q0.1 q0.2.1 q0.2.2))
            (k ∈ coverSetB π q0.1.wirePerm (westPipe q0.1 q0.2.1 q0.2.2)
              (southPipe q0.1 q0.2.1 q0.2.2)) := by
          cases kind <;> dsimp only <;> rw [hq0_w, hfib.1, hfib.2.1] <;> exact hk
        have hwπ0 : LeftWeakLE q0.1.wirePerm π := by rw [hq0_w]; exact hwπ
        have hq0_m : (q0.1, q0.2) ∈ partZero n π q0.1.wirePerm := by rw [hq0_w]; exact hq0.1
        have huniq := phiStep_inv_existsUnique hπ hπn hq0_red hwπ0 (kind := kind)
          (Or.inl ⟨hq0_m, by cases kind <;> exact hk0⟩)
        have hsp := phiStepInv_spec hπ hπn hq0_red hwπ0 (kind := kind)
          (Or.inl ⟨hq0_m, by cases kind <;> exact hk0⟩)
        rw [phiInvSeq_succ, phiInvSeq_zero]
        exact huniq.unique ⟨hz_inv.1, hz_al, hz_step⟩ ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.1⟩
      · set prev := phiInvSeq π kind k q0.1 q0.2 t
        have hmt : m - t < m := by omega
        have hprev_al : IsAligned π kind k prev.1 prev.2 := iht ▸ hterm.2.2.1 (m - t) hmt
        have hprev_inv := phiSeq_inv' hπ hπn hy_red (hy_w ▸ hwπ) (m - t)
          fun j hj ↦ hterm.2.2.1 j (lt_trans hj hmt)
        have hprev_red : prev.1.IsReduced := iht ▸ hprev_inv.1
        have hprev_w : prev.1.wirePerm = w := iht ▸ hprev_inv.2.trans hy_w
        have hz_props := phiStep_props hπ hπn hz_inv.1 (hz_inv.2 ▸ hy_w ▸ hwπ) hz_al
        have hprev_ne : southPipe prev.1 prev.2.1 prev.2.2 ≠ k := by
          rw [← hz_step]; exact hz_props.2.2.2.1
        have huniq := phiStep_inv_existsUnique hπ hπn hprev_red (hprev_w ▸ hwπ)
          (Or.inr ⟨hprev_al, hprev_ne⟩)
        have hsp := phiStepInv_spec hπ hπn hprev_red (hprev_w ▸ hwπ)
          (Or.inr ⟨hprev_al, hprev_ne⟩)
        rw [phiInvSeq_succ]
        exact huniq.unique ⟨hz_inv.1, hz_al, hz_step⟩ ⟨hsp.1, hsp.2.2.1, hsp.2.2.2.1⟩
  refine ⟨hchain, fun t ht1 htm ↦ ?_⟩
  set z := phiSeq π kind k y.1 y.2 (m - (t + 1))
  have hz_al : IsAligned π kind k z.1 z.2 := hterm.2.2.1 (m - (t + 1)) (by omega)
  have hz_inv := phiSeq_inv' hπ hπn hy_red (hy_w ▸ hwπ) (m - (t + 1))
    fun j hj ↦ hterm.2.2.1 j (by omega)
  have hz_props := phiStep_props hπ hπn hz_inv.1 (hz_inv.2 ▸ hy_w ▸ hwπ) hz_al
  have hm_sub : m - t = (m - (t + 1)) + 1 := by omega
  rw [← hchain t htm.le, hm_sub, phiSeq_succ]
  exact hz_props.2.2.2.1

private lemma phiABPreimage_eq_of_mem_fiber {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {kind : PairKind}
    {x : PipeDream n × (ℕ × ℕ)}
    (hx : match kind with | .A => x ∈ partA n π w | .B => x ∈ partB n π w) :
    let Q := match kind with | .A => phiA π x.1 x.2 | .B => phiB π x.1 x.2
    let k := match kind with | .A => westPipe x.1 x.2.1 x.2.2 | .B => southPipe x.1 x.2.1 x.2.2
    x = phiABPreimage π w kind Q k := by
  intro Q k
  cases kind with
  | A =>
    dsimp only at hx Q k ⊢
    obtain ⟨hsw, hred_y, hperm_y, hal_y⟩ := phiA_init_isAligned hπn hx
    obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partA_iff.mp hx).1
    have hred_x : x.1.IsReduced := (mem_reducedPipeDreams_iff.mp hx_pd).1
    have hsp_x := swapPD_spec hred_x hsw
    have hQ_cov : Q ∈ coversTarget n π w := by
      rw [show Q = phiMap π x from (phiMap_eq_phiA hx).symm]
      exact phiMap_mem_coversTarget hπ hπn hwπ (mem_partA_iff.mp hx).1
    have hk_cov := phiA_mem_coverSetA hπ hπn hwπ hx
    have hchain := phi_chain_eq_phiInvSeq hπ hπn hwπ (kind := .A)
      (y := (swapPD x.1 x.2, swapTarget x.1 x.2)) hred_y hperm_y hal_y hQ_cov
      (phiA_def π x.1 x.2).symm hk_cov
    have hterm := phiTermIdx_spec hπ hπn hred_y (hperm_y ▸ hwπ) hal_y
    set m := phiTermIdx π .A k (swapPD x.1 x.2) (swapTarget x.1 x.2)
    set q0 := phiZeroInv w Q
    have hy_eq : phiInvSeq π .A k q0.1 q0.2 m = (swapPD x.1 x.2, swapTarget x.1 x.2) := by
      have h := (hchain.1 m le_rfl).symm
      rwa [Nat.sub_self, phiSeq_zero] at h
    have hex : ∃ r ≥ 1, southPipe (phiInvSeq π .A k q0.1 q0.2 r).1
        (phiInvSeq π .A k q0.1 q0.2 r).2.1 (phiInvSeq π .A k q0.1 q0.2 r).2.2 = k :=
      ⟨m, hterm.1, by rw [hy_eq]; exact hsp_x.2.2.2.2.2.2.1⟩
    have hm_eq : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex = m := by
      refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex m
        ⟨hterm.1, by rw [hy_eq]; exact hsp_x.2.2.2.2.2.2.1⟩) ?_
      by_contra! hlt
      have hsp_find := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
      exact hchain.2 _ hsp_find.1 hlt hsp_find.2
    rw [phiABPreimage, dite_eq_left hex]
    dsimp only
    rw [hm_eq, hy_eq]
    exact Prod.ext (swapPD_swapPD hred_x hsw).symm (swapTarget_swapPD hred_x hsw).symm
  | B =>
    dsimp only at hx Q k ⊢
    obtain ⟨hx_pd, _, _⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp (mem_partB_iff.mp hx).1
    rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred_x, hperm_x⟩
    have hal_x := phiB_init_isAligned hπn hx
    have hQ_cov : Q ∈ coversTarget n π w := by
      rw [show Q = phiMap π x from (phiMap_eq_phiB hx).symm]
      exact phiMap_mem_coversTarget hπ hπn hwπ (mem_partB_iff.mp hx).1
    have hk_cov := phiB_mem_coverSetB hπ hπn hwπ hx
    have hchain := phi_chain_eq_phiInvSeq hπ hπn hwπ (kind := .B) (y := x)
      hred_x hperm_x hal_x hQ_cov (phiB_def π x.1 x.2).symm hk_cov
    have hterm := phiTermIdx_spec hπ hπn hred_x (hperm_x ▸ hwπ) hal_x
    set m := phiTermIdx π .B k x.1 x.2
    set q0 := phiZeroInv w Q
    have hy_eq : phiInvSeq π .B k q0.1 q0.2 m = x := by
      have h := (hchain.1 m le_rfl).symm
      rwa [Nat.sub_self, phiSeq_zero] at h
    have hex : ∃ r ≥ 1, southPipe (phiInvSeq π .B k q0.1 q0.2 r).1
        (phiInvSeq π .B k q0.1 q0.2 r).2.1 (phiInvSeq π .B k q0.1 q0.2 r).2.2 = k :=
      ⟨m, hterm.1, by rw [hy_eq]⟩
    have hm_eq : @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex = m := by
      refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex m
        ⟨hterm.1, by rw [hy_eq]⟩) ?_
      by_contra! hlt
      have hsp_find := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
      exact hchain.2 _ hsp_find.1 hlt hsp_find.2
    rw [phiABPreimage, dite_eq_left hex]
    dsimp only
    rw [hm_eq, hy_eq]

/-- Proposition (`prop:Phi_A/B bijection`, `.A` case): for `Q ∈ coversTarget n π w`, the map
`x ↦ westPipe x.1 x.2.1 x.2.2` gives a bijection `Φ_A⁻¹(Q) → coverSetA w ab.1 ab.2`. -/
theorem phiA_fiber_bijOn {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    let ab := bruhatCoverPair w Q.wirePerm
    Set.BijOn (fun x : PipeDream n × (ℕ × ℕ) ↦ westPipe x.1 x.2.1 x.2.2)
      {x : PipeDream n × (ℕ × ℕ) | x ∈ partA n π w ∧ phiA π x.1 x.2 = Q}
      (coverSetA w ab.1 ab.2 : Set ℕ) := by
  intro ab
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hk_eq ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only [ab]
    exact Finset.mem_coe.mpr (by simpa only [hx.2] using phiA_mem_coverSetA hπ hπn hwπ hx.1)
  · have h1 := phiABPreimage_eq_of_mem_fiber hπ hπn hwπ (kind := .A) hx₁.1
    have h2 := phiABPreimage_eq_of_mem_fiber hπ hπn hwπ (kind := .A) hx₂.1
    dsimp only at h1 h2 hk_eq ⊢
    rw [h1, h2, hx₁.2, hx₂.2, hk_eq]
  · have hp := phiABPreimage_mem_and_apply hπ hπn hwπ hQ (kind := .A) hk
    exact ⟨phiABPreimage π w .A Q k, ⟨hp.1, hp.2.1⟩, hp.2.2⟩

/-- Proposition (`prop:Phi_A/B bijection`, `.B` case): for `Q ∈ coversTarget n π w`, the map
`x ↦ southPipe x.1 x.2.1 x.2.2` gives a bijection `Φ_B⁻¹(Q) → coverSetB π w ab.1 ab.2`. -/
theorem phiB_fiber_bijOn {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    let ab := bruhatCoverPair w Q.wirePerm
    Set.BijOn (fun x : PipeDream n × (ℕ × ℕ) ↦ southPipe x.1 x.2.1 x.2.2)
      {x : PipeDream n × (ℕ × ℕ) | x ∈ partB n π w ∧ phiB π x.1 x.2 = Q}
      (coverSetB π w ab.1 ab.2 : Set ℕ) := by
  intro ab
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ hk_eq ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only [ab]
    exact Finset.mem_coe.mpr (by simpa only [hx.2] using phiB_mem_coverSetB hπ hπn hwπ hx.1)
  · have h1 := phiABPreimage_eq_of_mem_fiber hπ hπn hwπ (kind := .B) hx₁.1
    have h2 := phiABPreimage_eq_of_mem_fiber hπ hπn hwπ (kind := .B) hx₂.1
    dsimp only at h1 h2 hk_eq ⊢
    rw [h1, h2, hx₁.2, hx₂.2, hk_eq]
  · have hp := phiABPreimage_mem_and_apply hπ hπn hwπ hQ (kind := .B) hk
    exact ⟨phiABPreimage π w .B Q k, ⟨hp.1, hp.2.1⟩, hp.2.2⟩

/-- Fiber cardinality in `partZero n π w` for `phiMap` (`(\Phi.1z)`). -/
theorem card_filter_partZero_phiMap_eq {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    ((partZero n π w).filter fun x ↦ phiMap π x = Q).card = 1 := by
  have hbij := phiZero_bijOn hπ hπn hwπ
  have hq0 := phiZeroInv_mem_partZero hπ hπn hwπ hQ
  have hfilt : (partZero n π w).filter (fun x ↦ phiMap π x = Q) = {phiZeroInv w Q} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, heq⟩
      rw [phiMap_eq_phiZero hx] at heq
      exact hbij.injOn hx hq0.1 (heq.trans hq0.2.symm)
    · rintro rfl
      exact ⟨hq0.1, (phiMap_eq_phiZero hq0.1).trans hq0.2⟩
  rw [hfilt, Finset.card_singleton]

/-- Fiber cardinality in `partA n π w` for `phiMap` (`(\Phi.1a)`). -/
theorem card_filter_partA_phiMap_eq {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    let ab := bruhatCoverPair w Q.wirePerm
    ((partA n π w).filter fun x ↦ phiMap π x = Q).card = (coverSetA w ab.1 ab.2).card := by
  intro ab
  have hbij := phiA_fiber_bijOn hπ hπn hwπ hQ
  refine Finset.card_bij (fun x _ ↦ westPipe x.1 x.2.1 x.2.2) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ hk ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨hxA, heq⟩ := Finset.mem_filter.mp hx
    rw [phiMap_eq_phiA hxA] at heq
    exact hbij.mapsTo ⟨hxA, heq⟩
  · obtain ⟨hx₁A, heq₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂A, heq₂⟩ := Finset.mem_filter.mp hx₂
    rw [phiMap_eq_phiA hx₁A] at heq₁
    rw [phiMap_eq_phiA hx₂A] at heq₂
    exact hbij.injOn ⟨hx₁A, heq₁⟩ ⟨hx₂A, heq₂⟩ hk
  · obtain ⟨x, ⟨hxA, heq⟩, hkx⟩ := hbij.surjOn hk
    exact ⟨x, Finset.mem_filter.mpr ⟨hxA, (phiMap_eq_phiA hxA).trans heq⟩, hkx⟩

/-- Fiber cardinality in `partB n π w` for `phiMap` (`(\Phi.1b)`). -/
theorem card_filter_partB_phiMap_eq {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    let ab := bruhatCoverPair w Q.wirePerm
    ((partB n π w).filter fun x ↦ phiMap π x = Q).card = (coverSetB π w ab.1 ab.2).card := by
  intro ab
  have hbij := phiB_fiber_bijOn hπ hπn hwπ hQ
  refine Finset.card_bij (fun x _ ↦ southPipe x.1 x.2.1 x.2.2) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ hk ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨hxB, heq⟩ := Finset.mem_filter.mp hx
    rw [phiMap_eq_phiB hxB] at heq
    exact hbij.mapsTo ⟨hxB, heq⟩
  · obtain ⟨hx₁B, heq₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂B, heq₂⟩ := Finset.mem_filter.mp hx₂
    rw [phiMap_eq_phiB hx₁B] at heq₁
    rw [phiMap_eq_phiB hx₂B] at heq₂
    exact hbij.injOn ⟨hx₁B, heq₁⟩ ⟨hx₂B, heq₂⟩ hk
  · obtain ⟨x, ⟨hxB, heq⟩, hkx⟩ := hbij.surjOn hk
    exact ⟨x, Finset.mem_filter.mpr ⟨hxB, (phiMap_eq_phiB hxB).trans heq⟩, hkx⟩

/-- Total fiber cardinality for `phiMap` (`(\Phi.1)`): `|(Δ^π PD(w)).filter (phiMap π · = Q)| =
1 + |A(w, t_{ab} w)| + |B(w, t_{ab} w)|`. -/
theorem card_filter_deltaPDPairs_phiMap_eq {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    let ab := bruhatCoverPair w Q.wirePerm
    ((deltaPDPairs n π w).filter fun x ↦ phiMap π x = Q).card =
      1 + (coverSetA w ab.1 ab.2).card + (coverSetB π w ab.1 ab.2).card := by
  intro ab
  rw [← partZero_union_partA_union_partB, Finset.filter_union, Finset.filter_union]
  have hd0A : Disjoint ((partZero n π w).filter fun x ↦ phiMap π x = Q)
      ((partA n π w).filter fun x ↦ phiMap π x = Q) :=
    (disjoint_partZero_partA n π w).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd0AB : Disjoint (((partZero n π w).filter fun x ↦ phiMap π x = Q) ∪
      ((partA n π w).filter fun x ↦ phiMap π x = Q))
      ((partB n π w).filter fun x ↦ phiMap π x = Q) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_partZero_partB n π w).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
       (disjoint_partA_partB n π w).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
  rw [Finset.card_union_of_disjoint hd0AB, Finset.card_union_of_disjoint hd0A,
    card_filter_partZero_phiMap_eq hπ hπn hwπ hQ, card_filter_partA_phiMap_eq hπ hπn hwπ hQ,
    card_filter_partB_phiMap_eq hπ hπn hwπ hQ]

end FiberBijection

end Papers.arxiv_2508_11879
