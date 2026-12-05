module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosuke Sakata, Tsuyoshi Takagi, "An
   Algorithm for Computing the Leading Monomials of a Minimal Groebner Basis of Generic
   Sequences", arXiv:2505.10246, https://arxiv.org/abs/2505.10246. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10246.TerminationBounds

import Mathlib.Data.Finset.Max

/-!
# Candidate Monomial and Divisor Reductions: Tiers 1–4 (Sections 5–6)

This module formalizes Sections 5 and 6 of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 501–760):

* `lgbUpTo`, `reducedB`, `reducedB_eq_sdiff_topN` (`main.tex:511-520`): the degree-`≤ d`
  minimal leading monomials `L_G^{(d)}` and reduced degree-`d` non-divisible monomials
  `\widetilde{B}_d = B_d \ topN B_d N_d`.
* `smallestVar`: the smallest variable `x_t` (largest index `t : Fin n` under `degRevLex`)
  appearing in a nonconstant monomial.
* `tier1Candidates`, `tier1_eq` (**Theorem 4 / Tier 1**, `main.tex:531-554`): restricting
  candidate monomials to `\widetilde{M}_d = {x_i b | i ∈ {1, …, n}, b ∈ \widetilde{B}_{d-1}}`.
* `tier2Candidates`, `tier2_eq` (**Theorem 5 / Tier 2**, `main.tex:568-604`): restricting to
  variables `i ∈ {t, …, n}` where `x_t` is the smallest variable of `max(\widetilde{B}_{d-1})`.
* `tier3Candidates`, `tier3Free`, `tier3_eq` (**Theorem 6 / Tier 3**, `main.tex:619-649`): for a
  weakly reverse-lexicographic ideal, monomials `{x_i b | i > t, b ∈ \widetilde{B}_{d-1}}` are
  automatically outside `⟨L_G^{(d-1)}⟩`, so only `{x_t b | b ∈ \widetilde{B}_{d-1}}` need to be
  tested.
* `lgbDivByVar`, `tier4_eq`, `tier4_inter_eq` (**Theorem 7 / Tier 4**, `main.tex:740-759`,
  `773`): when testing `m ∈ {x_t b | b ∈ \widetilde{B}_{d-1}}`, only generators in
  `(L_G^{(d-1)})_{x_t} = {l ∈ L_G^{(d-1)} | x_t ∣ l}` (equivalently `⟨L_G^{(d-1)}⟩ ∩ ⟨x_t⟩`)
  need to be checked.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

section TierDefinitions

/-- The cumulative set `L_G^{(d)}` of minimal monomial generators of `J` of degree at most `d`
(`main.tex:511-519`). -/
noncomputable def lgbUpTo {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (minGeneratorsFinset (monomialExponents J)).filter fun a ↦ a.degree ≤ d

/-- Membership characterization of `lgbUpTo`. -/
theorem mem_lgbUpTo {k : Type*} [Field k] {n : ℕ} {J : Ideal (MvPolynomial (Fin n) k)} {d : ℕ}
    {a : Fin n →₀ ℕ} :
    a ∈ lgbUpTo J d ↔ a ∈ minGenerators (monomialExponents J) ∧ a.degree ≤ d := by
  simp [lgbUpTo, mem_minGeneratorsFinset]

/-- `lgbState n (hilbertSeries J) (d + 1) = lgbUpTo J d` for weakly reverse-lexicographic `J`. -/
theorem lgbState_succ_eq_lgbUpTo {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (d : ℕ) :
    lgbState n (hilbertSeries J) (d + 1) = lgbUpTo J d := by
  rw [lgbState_eq_minGenerators_lt hJ (d + 1), lgbUpTo]
  ext a
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ Nat.lt_succ_iff

/-- The reduced set `\widetilde{B}_d` of degree-`d` monomials not divisible by `L_G^{(d)}`
(`main.tex:513`). -/
noncomputable def reducedB {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) : Finset (Fin n →₀ ℕ) :=
  nonDivisibleMonomials n (lgbUpTo J d) d

/-- `reducedB J d` equals `nonDivisibleMonomials n (lgbUpTo J d) d`. -/
theorem reducedB_eq_nonDivisibleMonomials {k : Type*} [Field k] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (d : ℕ) :
    reducedB J d = nonDivisibleMonomials n (lgbUpTo J d) d := by rfl

/-- Membership in `reducedB J d`: degree `d` monomials not belonging to `monomialExponents J`. -/
theorem mem_reducedB_iff {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} {d : ℕ} {a : Fin n →₀ ℕ} :
    a ∈ reducedB J d ↔ a.degree = d ∧ a ∉ monomialExponents J := by
  rw [reducedB, mem_nonDivisibleMonomials]
  refine and_congr_right fun hadeg ↦ ⟨fun hnot haJ ↦ ?_, fun haNotJ l hl hla ↦ ?_⟩
  · obtain ⟨g, hgmin, hga⟩ := exists_mem_minGenerators_le haJ
    have hgdeg : g.degree ≤ d := hadeg ▸ Finsupp.degree_mono hga
    exact hnot g (Finset.mem_filter.2 ⟨mem_minGeneratorsFinset.2 hgmin, hgdeg⟩) hga
  · rw [lgbUpTo, Finset.mem_filter, mem_minGeneratorsFinset] at hl
    exact haNotJ (monomialExponents_upward_closed (mem_minGenerators_iff.1 hl.1).1 hla)

/-- **Observation (`main.tex:517`)**: for any weakly reverse-lexicographic monomial ideal `J` and
any degree `d`, `\widetilde{B}_d = B_d \ topN B_d N_d`, where `B_d = nonDivisibleMonomials n
(lgbState n (hilbertSeries J) d) d` and `N_d = #B_d - h_{R/J}(d)`. -/
theorem reducedB_eq_sdiff_topN {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (d : ℕ) :
    let B := nonDivisibleMonomials n (lgbState n (hilbertSeries J) d) d
    let N := B.card - (PowerSeries.coeff d (hilbertSeries J)).toNat
    reducedB J d = B \ topN B N := by
  dsimp only
  set L_prev := lgbState n (hilbertSeries J) d
  set B := nonDivisibleMonomials n L_prev d
  set N := B.card - (PowerSeries.coeff d (hilbertSeries J)).toNat
  have hstep : lgbState n (hilbertSeries J) (d + 1) = L_prev ∪ topN B N :=
    lgbState_succ_eq n (hilbertSeries J) d
  rw [lgbState_succ_eq_lgbUpTo hJ d] at hstep
  ext a
  rw [reducedB, mem_nonDivisibleMonomials, Finset.mem_sdiff, mem_nonDivisibleMonomials, hstep]
  constructor
  · rintro ⟨hadeg, hnot⟩
    refine ⟨⟨hadeg, fun l hl ↦ hnot l (Finset.mem_union_left _ hl)⟩, fun hatop ↦ ?_⟩
    exact hnot a (Finset.mem_union_right _ hatop) le_rfl
  · rintro ⟨⟨hadeg, hnot_prev⟩, hanot_top⟩
    refine ⟨hadeg, fun l hl hla ↦ ?_⟩
    rcases Finset.mem_union.1 hl with hl_prev | hl_top
    · exact hnot_prev l hl_prev hla
    · have hl_deg : l.degree = d := (mem_nonDivisibleMonomials.1 (topN_subset B N hl_top)).1
      have hlt_or_eq : l < a ∨ l = a := hla.lt_or_eq
      rcases hlt_or_eq with hlt | rfl
      · have := degree_lt_of_lt hlt
        omega
      · exact hanot_top hl_top

/-- Any monomial of positive degree has nonempty support. -/
theorem support_nonempty_of_degree_pos {n : ℕ} {r : Fin n →₀ ℕ} (h : 0 < r.degree) :
    r.support.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
  rw [hempty, map_zero] at h
  exact lt_irrefl 0 h

/-- The smallest variable (largest index in `Fin n` under `degRevLex`) appearing with positive
exponent in a nonconstant monomial `r`. -/
def smallestVar {n : ℕ} (r : Fin n →₀ ℕ) (hr : r.support.Nonempty) : Fin n :=
  r.support.max' hr

/-- `smallestVar r hr` has positive exponent in `r`. -/
theorem smallestVar_pos {n : ℕ} (r : Fin n →₀ ℕ) (hr : r.support.Nonempty) :
    0 < r (smallestVar r hr) :=
  Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (Finset.max'_mem r.support hr))

/-- Every variable strictly smaller than `smallestVar r hr` (index `> smallestVar r hr`) has
exponent `0` in `r`. -/
theorem eq_zero_of_gt_smallestVar {n : ℕ} (r : Fin n →₀ ℕ) (hr : r.support.Nonempty)
    {j : Fin n} (hj : smallestVar r hr < j) : r j = 0 := by
  by_contra hne
  have hle : j ≤ smallestVar r hr := Finset.le_max' r.support j (Finsupp.mem_support_iff.2 hne)
  exact not_le_of_gt hj hle

/-- If `b' ≼[degRevLex] r` have the same positive degree and `t = smallestVar r hr`, then `b'`
contains some variable `x_p` with `p ≥ t`. -/
theorem exists_ge_smallestVar_pos_of_le_degRevLex {n : ℕ} {r b' : Fin n →₀ ℕ}
    (hr : r.support.Nonempty) (hdeg : b'.degree = r.degree)
    (hle : (degRevLex (σ := Fin n)).toSyn b' ≤ (degRevLex (σ := Fin n)).toSyn r) :
    ∃ p : Fin n, smallestVar r hr ≤ p ∧ 0 < b' p := by
  by_contra hnone
  push Not at hnone
  have hb0 : ∀ j, smallestVar r hr ≤ j → b' j = 0 := fun j hj ↦ Nat.eq_zero_of_le_zero (hnone j hj)
  have hlt : (degRevLex (σ := Fin n)).toSyn r < (degRevLex (σ := Fin n)).toSyn b' :=
    degRevLex_lt_of_vanish_ge hdeg.symm ⟨smallestVar r hr, le_rfl, smallestVar_pos r hr⟩ hb0
  exact not_lt_of_ge hle hlt

/-- **Tier 1 candidate set** (`main.tex:532`):
`\widetilde{M}_d = {x_i b | i ∈ {1, …, n}, b ∈ B_prev}`. -/
noncomputable def tier1Candidates (n : ℕ) (B_prev : Finset (Fin n →₀ ℕ)) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦ B_prev.image fun b ↦ b + Finsupp.single i 1

/-- **Tier 2 candidate set** (`main.tex:571`):
`\widetilde{M}_d = {x_i b | i ∈ {t, …, n}, b ∈ B_prev}`. -/
noncomputable def tier2Candidates {n : ℕ} (t : Fin n) (B_prev : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  (Finset.univ.filter fun i : Fin n ↦ t ≤ i).biUnion fun i ↦
    B_prev.image fun b ↦ b + Finsupp.single i 1

/-- Membership characterization of `tier2Candidates`. -/
theorem mem_tier2Candidates {n : ℕ} {t : Fin n} {B_prev : Finset (Fin n →₀ ℕ)} {m : Fin n →₀ ℕ} :
    m ∈ tier2Candidates t B_prev ↔
      ∃ i : Fin n, t ≤ i ∧ ∃ b ∈ B_prev, b + Finsupp.single i 1 = m := by
  simp [tier2Candidates]

/-- **Tier 3 / Tier 4 tested candidate set** (`main.tex:622,743`):
`\widetilde{M}_d = {x_t b | b ∈ B_prev}`. -/
noncomputable def tier3Candidates {n : ℕ} (t : Fin n) (B_prev : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  B_prev.image fun b ↦ b + Finsupp.single t 1

/-- **Tier 3 / Tier 4 unchecked set** (`main.tex:626,747`):
`{x_i b | i ∈ {t + 1, …, n}, b ∈ B_prev}`. -/
noncomputable def tier3Free {n : ℕ} (t : Fin n) (B_prev : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  (Finset.univ.filter fun i : Fin n ↦ t < i).biUnion fun i ↦
    B_prev.image fun b ↦ b + Finsupp.single i 1

/-- **Tier 4 relevant divisor subset** `(L_G^{(d-1)})_{x_t} = {l ∈ L | x_t ∣ l}`
(`main.tex:756,773`). -/
def lgbDivByVar {n : ℕ} (L : Finset (Fin n →₀ ℕ)) (t : Fin n) : Finset (Fin n →₀ ℕ) :=
  L.filter fun l ↦ 0 < l t

end TierDefinitions

section TierTheorems

/-- **Theorem 4 (Tier 1)** (`main.tex:531-554`): for any finite set `L` of monomials and any
degree `d = d' + 1 ≥ 1`, letting `\widetilde{B}_{d-1} = nonDivisibleMonomials n L d'` and
`\widetilde{M}_d = {x_i b | i ∈ {1, …, n}, b ∈ \widetilde{B}_{d-1}}`, we have
`B_d = {m ∈ \widetilde{M}_d | m ∉ ⟨L⟩}`. -/
theorem tier1_eq (n : ℕ) (L : Finset (Fin n →₀ ℕ)) (d' : ℕ) :
    nonDivisibleMonomials n L (d' + 1) =
      (tier1Candidates n (nonDivisibleMonomials n L d')).filter fun m ↦ ∀ l ∈ L, ¬ l ≤ m := by
  ext m
  simp only [mem_nonDivisibleMonomials, Finset.mem_filter, tier1Candidates, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hmdeg, hnotdiv⟩
    refine ⟨?_, hnotdiv⟩
    have hsupp : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
      subst hempty
      simp at hmdeg
    obtain ⟨i, hi⟩ := hsupp
    have hi_pos : 0 < m i := Nat.pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    let b := m - Finsupp.single i 1
    have hb_add : b + Finsupp.single i 1 = m := by
      ext j
      simp only [b, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · simp
    have hb_deg : b.degree = d' := by
      have h1 := congrArg Finsupp.degree hb_add
      rw [map_add, hmdeg, Finsupp.degree_single] at h1
      omega
    refine ⟨i, b, ⟨hb_deg, fun l hl hlb ↦ hnotdiv l hl (hlb.trans (hb_add ▸ le_self_add))⟩, hb_add⟩
  · rintro ⟨⟨i, b, ⟨hbdeg, _⟩, rfl⟩, hnotdiv⟩
    exact ⟨by rw [map_add, hbdeg, Finsupp.degree_single], hnotdiv⟩

/-- **Theorem 5 (Tier 2)** (`main.tex:568-604`): for any finite set `L` of monomials and any
degree `d = d' + 1` with `1 ≤ d'`, if `\widetilde{B}_{d-1} = nonDivisibleMonomials n L d'` is
nonempty with `degRevLex`-maximum `r` and smallest variable `x_t` (`t = smallestVar r _`), then
`B_d = {m ∈ tier2Candidates t \widetilde{B}_{d-1} | m ∉ ⟨L⟩}`. -/
theorem tier2_eq {n : ℕ} (L : Finset (Fin n →₀ ℕ)) {d' : ℕ} (hd' : 1 ≤ d')
    (hB : (nonDivisibleMonomials n L d').Nonempty) :
    let B_prev := nonDivisibleMonomials n L d'
    let r := maxDegRevLex B_prev hB
    let hr : r.support.Nonempty := support_nonempty_of_degree_pos
      (((mem_nonDivisibleMonomials.1 (maxDegRevLex_mem B_prev hB)).1).symm ▸ hd')
    let t := smallestVar r hr
    nonDivisibleMonomials n L (d' + 1) =
      (tier2Candidates t B_prev).filter fun m ↦ ∀ l ∈ L, ¬ l ≤ m := by
  dsimp only
  set B_prev := nonDivisibleMonomials n L d'
  set r := maxDegRevLex B_prev hB
  have hrdeg : r.degree = d' := (mem_nonDivisibleMonomials.1 (maxDegRevLex_mem B_prev hB)).1
  have hr : r.support.Nonempty := support_nonempty_of_degree_pos (by omega)
  set t := smallestVar r hr
  rw [tier1_eq n L d']
  ext m
  simp only [Finset.mem_filter, tier1Candidates, tier2Candidates, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, b', hb', rfl⟩, hnotdiv⟩
    refine ⟨?_, hnotdiv⟩
    by_cases hqt : t ≤ q
    · exact ⟨q, hqt, b', hb', rfl⟩
    · have hb'deg : b'.degree = r.degree := (mem_nonDivisibleMonomials.1 hb').1.trans hrdeg.symm
      have hle : (degRevLex (σ := Fin n)).toSyn b' ≤ (degRevLex (σ := Fin n)).toSyn r :=
        le_maxDegRevLex hB hb'
      obtain ⟨p, htp, hp_pos⟩ := exists_ge_smallestVar_pos_of_le_degRevLex hr hb'deg hle
      let b'' := b' - Finsupp.single p 1
      have hb''_add : b'' + Finsupp.single p 1 = b' := by
        ext j
        simp only [b'', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hj
        · subst hj; omega
        · simp
      let b_new := b'' + Finsupp.single q 1
      have hsum : b_new + Finsupp.single p 1 = b' + Finsupp.single q 1 := by
        dsimp only [b_new]
        rw [add_right_comm, hb''_add]
      have hb_new_deg : b_new.degree = d' := by
        have h1 : b_new.degree + (Finsupp.single p 1).degree =
            b'.degree + (Finsupp.single q 1).degree := by
          rw [← map_add, ← map_add, hsum]
        rw [Finsupp.degree_single, Finsupp.degree_single, (mem_nonDivisibleMonomials.1 hb').1] at h1
        omega
      have hb_new_mem : b_new ∈ B_prev := by
        rw [mem_nonDivisibleMonomials]
        refine ⟨hb_new_deg, fun l hl hlb ↦ hnotdiv l hl (hlb.trans (hsum ▸ le_self_add))⟩
      exact ⟨p, htp, b_new, hb_new_mem, hsum⟩
  · rintro ⟨⟨i, _, b, hb, rfl⟩, hnotdiv⟩
    exact ⟨⟨i, b, hb, rfl⟩, hnotdiv⟩

/-- The smallest variable `x_t` appearing in the `degRevLex`-largest monomial of
`\widetilde{B}_{d'}` (`main.tex:620,741`). -/
noncomputable abbrev reducedBPivotVar {k : Type*} [Field k] {n d' : ℕ}
    (J : Ideal (MvPolynomial (Fin n) k)) (hd' : 1 ≤ d') (hB : (reducedB J d').Nonempty) : Fin n :=
  smallestVar (maxDegRevLex (reducedB J d') hB)
    (support_nonempty_of_degree_pos
      (((mem_reducedB_iff.1 (maxDegRevLex_mem (reducedB J d') hB)).1).symm ▸ hd'))

/-- Core lemma of **Theorem 6 (Tier 3)** (`main.tex:640-648`): for a weakly reverse-lexicographic
monomial ideal `J`, every monomial `x_p b'` with `p > t` (where `x_t` is the smallest variable of
`max(\widetilde{B}_{d-1})`) and `b' ∈ \widetilde{B}_{d-1}` is already outside `⟨L_G^{(d-1)}⟩`. -/
theorem not_div_of_gt_smallestVar_of_isWeaklyRevLex {k : Type*} [Field k] {n d' : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (hd' : 1 ≤ d')
    (hB : (reducedB J d').Nonempty) :
    ∀ p : Fin n, reducedBPivotVar J hd' hB < p → ∀ b' ∈ reducedB J d',
      ∀ l ∈ lgbUpTo J d', ¬ l ≤ b' + Finsupp.single p 1 := by
  set r := maxDegRevLex (reducedB J d') hB
  have hr_mem : r ∈ reducedB J d' := maxDegRevLex_mem (reducedB J d') hB
  have hrdeg : r.degree = d' := (mem_reducedB_iff.1 hr_mem).1
  have hrnotJ : r ∉ monomialExponents J := (mem_reducedB_iff.1 hr_mem).2
  have hr : r.support.Nonempty := support_nonempty_of_degree_pos (by omega)
  have hJ_wrl := (isWeaklyRevLex_iff.1 hJ).2
  intro p htp b' hb' l hl hdiv
  have hl_not_b' : ¬ l ≤ b' := (mem_nonDivisibleMonomials.1 hb').2 l hl
  have hlp_pos : 0 < l p := by
    by_contra h0
    have hlp0 : l p = 0 := Nat.eq_zero_of_le_zero (not_lt.1 h0)
    apply hl_not_b'
    intro j
    by_cases hjp : j = p
    · subst hjp; omega
    · have hj := hdiv j
      simpa [Finsupp.add_apply, Finsupp.single_apply, hjp] using hj
  rw [lgbUpTo, Finset.mem_filter, mem_minGeneratorsFinset] at hl
  have hldeg_le : l.degree ≤ r.degree := hrdeg.symm ▸ hl.2
  obtain ⟨s, hsr, hsdeg⟩ := exists_le_degree_eq hldeg_le
  have hs_vanish : ∀ j, p ≤ j → s j = 0 := fun j hpj ↦
    Nat.eq_zero_of_le_zero
      ((hsr j).trans (eq_zero_of_gt_smallestVar r hr (lt_of_lt_of_le htp hpj)).le)
  have hlt : (degRevLex (σ := Fin n)).toSyn l < (degRevLex (σ := Fin n)).toSyn s :=
    degRevLex_lt_of_vanish_ge hsdeg.symm ⟨p, le_rfl, hlp_pos⟩ hs_vanish
  have hsJ : s ∈ monomialExponents J := hJ_wrl l hl.1 s hsdeg hlt
  exact hrnotJ (monomialExponents_upward_closed hsJ hsr)

/-- **Theorem 6 (Tier 3)** (`main.tex:619-649`): for a weakly reverse-lexicographic monomial ideal
`J` and degree `d = d' + 1 ≥ 2`, if `\widetilde{B}_{d-1} = reducedB J d'` is nonempty with
`degRevLex`-maximum `r` and smallest variable `x_t` (`t = reducedBPivotVar J hd' hB`), then
`B_d = {m ∈ {x_t b | b ∈ \widetilde{B}_{d-1}} | m ∉ ⟨L_G^{(d-1)}⟩} ∪ {x_i b | i > t, b ∈
\widetilde{B}_{d-1}}`. -/
theorem tier3_eq {k : Type*} [Field k] {n d' : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (hd' : 1 ≤ d')
    (hB : (reducedB J d').Nonempty) :
    nonDivisibleMonomials n (lgbUpTo J d') (d' + 1) =
      ((tier3Candidates (reducedBPivotVar J hd' hB) (reducedB J d')).filter
          fun m ↦ ∀ l ∈ lgbUpTo J d', ¬ l ≤ m) ∪
        tier3Free (reducedBPivotVar J hd' hB) (reducedB J d') := by
  set t := reducedBPivotVar J hd' hB
  have h2 : nonDivisibleMonomials n (lgbUpTo J d') (d' + 1) =
      (tier2Candidates t (reducedB J d')).filter fun m ↦ ∀ l ∈ lgbUpTo J d', ¬ l ≤ m :=
    tier2_eq (lgbUpTo J d') hd' hB
  rw [h2]
  have hpart : tier2Candidates t (reducedB J d') =
      tier3Candidates t (reducedB J d') ∪ tier3Free t (reducedB J d') := by
    ext m
    simp only [tier2Candidates, tier3Candidates, tier3Free, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hti, b, hb, rfl⟩
      rcases hti.eq_or_lt with rfl | hlt
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨i, hlt, b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | ⟨i, hlt, b, hb, rfl⟩)
      · exact ⟨t, le_rfl, b, hb, rfl⟩
      · exact ⟨i, hlt.le, b, hb, rfl⟩
  rw [hpart, Finset.filter_union]
  congr 1
  refine Finset.filter_true_of_mem fun m hm ↦ ?_
  simp only [tier3Free, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image] at hm
  obtain ⟨p, htp, b', hb', rfl⟩ := hm
  exact not_div_of_gt_smallestVar_of_isWeaklyRevLex hJ hd' hB p htp b' hb'

/-- Core lemma of **Theorem 7 (Tier 4)** (`main.tex:752-756`): for `b' ∈ nonDivisibleMonomials n L
d'`, testing whether `x_t b'` is divisible by any `l ∈ L` is equivalent to testing only the
subset `(L)_{x_t} = {l ∈ L | x_t ∣ l}`. -/
theorem tier4_div_iff {n d' : ℕ} (L : Finset (Fin n →₀ ℕ)) (t : Fin n)
    {b' : Fin n →₀ ℕ} (hb' : b' ∈ nonDivisibleMonomials n L d') :
    (∀ l ∈ L, ¬ l ≤ b' + Finsupp.single t 1) ↔
      (∀ l ∈ lgbDivByVar L t, ¬ l ≤ b' + Finsupp.single t 1) := by
  constructor
  · intro h l hl
    exact h l (Finset.mem_filter.1 hl).1
  · intro h l hl hdiv
    have hnot : ¬ l ≤ b' := (mem_nonDivisibleMonomials.1 hb').2 l hl
    have hlt_pos : 0 < l t := by
      by_contra h0
      have hlt0 : l t = 0 := Nat.eq_zero_of_le_zero (not_lt.1 h0)
      apply hnot
      intro j
      by_cases hjt : j = t
      · subst hjt; omega
      · have hj := hdiv j
        simpa [Finsupp.add_apply, Finsupp.single_apply, hjt] using hj
    exact h l (Finset.mem_filter.2 ⟨hl, hlt_pos⟩) hdiv

/-- **Theorem 7 (Tier 4, strong generator-subset form)** (`main.tex:740-759, 773`): under the
hypotheses of Theorem 6, it suffices to check `m ∈ \widetilde{M}_d = {x_t b | b ∈
\widetilde{B}_{d-1}}` only against `(L_G^{(d-1)})_{x_t} = {l ∈ L_G^{(d-1)} | x_t ∣ l}`. -/
theorem tier4_eq {k : Type*} [Field k] {n d' : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (hd' : 1 ≤ d')
    (hB : (reducedB J d').Nonempty) :
    nonDivisibleMonomials n (lgbUpTo J d') (d' + 1) =
      ((tier3Candidates (reducedBPivotVar J hd' hB) (reducedB J d')).filter fun m ↦
          ∀ l ∈ lgbDivByVar (lgbUpTo J d') (reducedBPivotVar J hd' hB), ¬ l ≤ m) ∪
        tier3Free (reducedBPivotVar J hd' hB) (reducedB J d') := by
  rw [tier3_eq hJ hd' hB]
  congr 1
  ext m
  simp only [Finset.mem_filter]
  refine and_congr_right fun hm ↦ ?_
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hm
  exact tier4_div_iff (lgbUpTo J d') (reducedBPivotVar J hd' hB) hb'

/-- **Theorem 7 (Tier 4, displayed ideal-intersection form)** (`main.tex:747`):
`B_d = {m ∈ \widetilde{M}_d | m ∉ ⟨L_G^{(d-1)}⟩ ∩ ⟨x_t⟩} ∪ {x_i b | i > t, b ∈
\widetilde{B}_{d-1}}`. -/
theorem tier4_inter_eq {k : Type*} [Field k] {n d' : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J) (hd' : 1 ≤ d')
    (hB : (reducedB J d').Nonempty) :
    (nonDivisibleMonomials n (lgbUpTo J d') (d' + 1) : Set (Fin n →₀ ℕ)) =
      {m ∈ (tier3Candidates (reducedBPivotVar J hd' hB) (reducedB J d') : Set (Fin n →₀ ℕ)) |
          MvPolynomial.monomial m (1 : k) ∉
            monomialIdeal k (lgbUpTo J d' : Set (Fin n →₀ ℕ)) ⊓
              Ideal.span {MvPolynomial.X (reducedBPivotVar J hd' hB)}} ∪
        (tier3Free (reducedBPivotVar J hd' hB) (reducedB J d') : Set (Fin n →₀ ℕ)) := by
  rw [tier3_eq hJ hd' hB, Finset.coe_union, Finset.coe_filter]
  congr 1
  ext m
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hm ↦ ?_
  obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 hm
  have hmemX : MvPolynomial.monomial (b' + Finsupp.single (reducedBPivotVar J hd' hB) 1) (1 : k) ∈
      Ideal.span {MvPolynomial.X (reducedBPivotVar J hd' hB)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨MvPolynomial.monomial b' (1 : k), ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
  rw [Submodule.mem_inf, and_iff_left hmemX, monomial_mem_monomialIdeal_iff]
  simp

end TierTheorems

end Papers.arxiv_2505_10246
