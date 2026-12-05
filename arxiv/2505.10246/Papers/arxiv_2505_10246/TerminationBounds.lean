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

public import Papers.arxiv_2505_10246.LGB

import Mathlib.Data.Finset.Card

/-!
# Termination Degree Bounds for LGB (Section 4)

This module formalizes Section 4 of Sakata–Takagi (`arXiv:2505.10246`,
`main.tex` lines 463–500):

* **Section 4.1 (`n ≤ m`, `main.tex:467-480`)**:
  - `degreeOfRegularity`: the degree of regularity `D` of a finite Hilbert series (the smallest
    integer such that all coefficients of degree `≥ D` vanish, equal to `deg(H) + 1` when `H ≠ 0`).
  - `degree_le_of_hilbertFunction_eq_zero`: if `h_{R/J}(D) = 0`, every minimal monomial generator
    of `J` has degree `≤ D`.
  - `lgbState_eq_minGenerators_of_le`, `lgbState_eq_leadingMonomials_generic_of_le`: stopping
    `LGB` after degree `D` recovers all minimal leading monomials without invoking `HPS`.
* **Section 4.2 (`n > m`, `main.tex:482-500`)**:
  - `macaulayBound`: the Macaulay bound `∑_{i=1}^m (d_i - 1) + 1`.
  - `not_last_dvd_minGenerator_of_hilbertFunction_mono`: if a weakly reverse-lexicographic
    monomial ideal `J ⊆ k[x_1, …, x_{n+1}]` has nondecreasing Hilbert function, no minimal
    generator of `J` is divisible by `x_{n+1}`.
  - `degree_le_macaulayBound_of_isWeaklyRevLex`, `lgbState_eq_minGenerators_of_gt`,
    `lgbState_eq_leadingMonomials_generic_of_gt`: by descending `n - m` variables, every minimal
    generator of a weakly reverse-lexicographic ideal with Fröberg Hilbert series has degree at
    most the Macaulay bound, so stopping `LGB` after degree `macaulayBound d` recovers all minimal
    leading monomials.
-/

public section

namespace Papers.arxiv_2505_10246

open MvPolynomial Finsupp
open scoped MonomialOrder

section DegreeOfRegularity

/-- The **degree of regularity** of a power series `H ∈ ℤ⟦z⟧` that eventually vanishes
(`main.tex:471-475`): the smallest `D : ℕ` such that `coeff t H = 0` for all `t ≥ D`.
When `H ≠ 0`, `D = deg(H) + 1`. -/
noncomputable def degreeOfRegularity (H : PowerSeries ℤ)
    (hfin : ∃ k, ∀ t ≥ k, PowerSeries.coeff t H = 0) : ℕ := by
  classical
  exact Nat.find hfin

/-- Every coefficient of `H` at degree `t ≥ degreeOfRegularity H hfin` vanishes. -/
theorem coeff_eq_zero_of_ge_degreeOfRegularity {H : PowerSeries ℤ}
    (hfin : ∃ k, ∀ t ≥ k, PowerSeries.coeff t H = 0) {t : ℕ}
    (ht : degreeOfRegularity H hfin ≤ t) :
    PowerSeries.coeff t H = 0 := by
  classical
  exact Nat.find_spec hfin t ht

/-- Minimality of `degreeOfRegularity`: if `H` vanishes from degree `k` onward, then
`degreeOfRegularity H hfin ≤ k`. -/
theorem degreeOfRegularity_le {H : PowerSeries ℤ}
    (hfin : ∃ k, ∀ t ≥ k, PowerSeries.coeff t H = 0) {k : ℕ}
    (hk : ∀ t ≥ k, PowerSeries.coeff t H = 0) :
    degreeOfRegularity H hfin ≤ k := by
  classical
  exact Nat.find_min' hfin hk

/-- If `coeff 0 H ≠ 0`, then `degreeOfRegularity H hfin` is positive and the coefficient at
`degreeOfRegularity H hfin - 1` is nonzero (so `degreeOfRegularity H hfin = deg(H) + 1`). -/
theorem coeff_pred_degreeOfRegularity_ne_zero {H : PowerSeries ℤ}
    (hfin : ∃ k, ∀ t ≥ k, PowerSeries.coeff t H = 0) (h0 : PowerSeries.coeff 0 H ≠ 0) :
    0 < degreeOfRegularity H hfin ∧
      PowerSeries.coeff (degreeOfRegularity H hfin - 1) H ≠ 0 := by
  classical
  have hpos : 0 < degreeOfRegularity H hfin := by
    by_contra hle
    have hzero : degreeOfRegularity H hfin = 0 := Nat.eq_zero_of_le_zero (not_lt.1 hle)
    exact h0 (coeff_eq_zero_of_ge_degreeOfRegularity hfin (hzero ▸ le_rfl))
  refine ⟨hpos, ?_⟩
  rw [degreeOfRegularity] at hpos ⊢
  have hnot := Nat.find_min hfin (Nat.sub_lt hpos zero_lt_one)
  push Not at hnot
  obtain ⟨t, htge, htne⟩ := hnot
  have htlt : t < Nat.find hfin := by
    by_contra hge
    exact htne (Nat.find_spec hfin t (not_lt.1 hge))
  have hteq : t = Nat.find hfin - 1 := by omega
  rwa [← hteq]

/-- **Section 4.1 (`main.tex:477-479`)**: if a monomial ideal `J ⊆ k[x_1, …, x_n]` satisfies
`h_{R/J}(D) = 0`, then every minimal generator of `J` has degree at most `D`. -/
theorem degree_le_of_hilbertFunction_eq_zero {k : Type*} [Field k] {n D : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsMonomialIdeal J)
    (hD : hilbertFunction J D = 0) {a : Fin n →₀ ℕ}
    (ha : a ∈ minGenerators (monomialExponents J)) :
    a.degree ≤ D := by
  classical
  by_contra hgt
  have hlt : D < a.degree := not_le.1 hgt
  obtain ⟨b, hba, hbdeg⟩ := exists_le_degree_eq hlt.le
  rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ D] at hD
  set S := (monomialsOfDegree (Fin n) D).filter fun x ↦ x ∉ monomialExponents J
  have hS_eq : {x : Fin n →₀ ℕ | x.degree = D ∧ x ∉ monomialExponents J} = (S : Set _) := by
    ext x; simp [S, mem_monomialsOfDegree]
  rw [hS_eq, Set.ncard_coe_finset, Finset.card_eq_zero] at hD
  have hbJ : b ∈ monomialExponents J := by
    by_contra hbnot
    have hbS : b ∈ S := Finset.mem_filter.2 ⟨mem_monomialsOfDegree.2 hbdeg, hbnot⟩
    rw [hD] at hbS
    exact Finset.notMem_empty b hbS
  have hne : b ≠ a := fun h ↦ by subst h; omega
  exact hne ((mem_minGenerators_iff.1 ha).2 b hbJ hba)

/-- If `J` is weakly reverse-lexicographic and `hilbertFunction J D = 0`, then running `LGB` up to
degree `D` (i.e. `lgbState n (hilbertSeries J) (D + 1)`) recovers all minimal generators of `J`. -/
theorem lgbState_eq_minGenerators_of_hilbertFunction_eq_zero {k : Type*} [Field k] {n D : ℕ}
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J)
    (hD : hilbertFunction J D = 0) :
    lgbState n (hilbertSeries J) (D + 1) = minGeneratorsFinset (monomialExponents J) := by
  rw [lgbState_eq_minGenerators_lt hJ (D + 1)]
  refine Finset.filter_true_of_mem fun a ha ↦ ?_
  have hle := degree_le_of_hilbertFunction_eq_zero (isWeaklyRevLex_iff.1 hJ).1 hD
    (mem_minGeneratorsFinset.1 ha)
  omega

/-- **Section 4.1 bound for `n ≤ m` (`main.tex:471-479`)**: for any weakly reverse-lexicographic
monomial ideal `J` with Hilbert series `frobergSeries n d` (`n ≤ m`), every minimal generator of
`J` has degree `≤ D = degreeOfRegularity (frobergSeries n d) _` and `lgbState n H (D + 1)`
equals `minGeneratorsFinset (monomialExponents J)`. -/
theorem lgbState_eq_minGenerators_of_le {k : Type*} [Field k] {n m : ℕ} (hnm : n ≤ m)
    (d : Fin m → ℕ) {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsWeaklyRevLex J)
    (hH : hilbertSeries J = frobergSeries n d) :
    let D := degreeOfRegularity (frobergSeries n d) (exists_frobergSeries_eq_zero_from_of_le hnm d)
    (∀ a ∈ minGenerators (monomialExponents J), a.degree ≤ D) ∧
    lgbState n (frobergSeries n d) (D + 1) = minGeneratorsFinset (monomialExponents J) := by
  dsimp only
  set hfin := exists_frobergSeries_eq_zero_from_of_le hnm d
  set D := degreeOfRegularity (frobergSeries n d) hfin
  have hJD : hilbertFunction J D = 0 := by
    have hc : (hilbertFunction J D : ℤ) = PowerSeries.coeff D (frobergSeries n d) := by
      rw [← coeff_hilbertSeries, hH]
    rw [coeff_eq_zero_of_ge_degreeOfRegularity hfin le_rfl] at hc
    exact Int.ofNat.inj hc
  refine ⟨fun a ha ↦ degree_le_of_hilbertFunction_eq_zero (isWeaklyRevLex_iff.1 hJ).1 hJD ha, ?_⟩
  rw [← hH]
  exact lgbState_eq_minGenerators_of_hilbertFunction_eq_zero hJ hJD

/-- **Section 4.1 (generic sequence form)**: under the Moreno–Socías conjecture over an infinite
field `k`, when `n ≤ m`, running `LGB` up to the degree of regularity `D` recovers the leading
monomials of every minimal `degRevLex` Gröbner basis of a generic sequence `F`. -/
theorem lgbState_eq_leadingMonomials_generic_of_le {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) {n m : ℕ} (hnm : n ≤ m) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) :
    let D := degreeOfRegularity (frobergSeries n d) (exists_frobergSeries_eq_zero_from_of_le hnm d)
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      ∀ G : Set (MvPolynomial (Fin n) k),
        IsMinimalGroebnerBasis (degRevLex (σ := Fin n)) G (seqIdeal F) →
          (lgbState n (frobergSeries n d) (D + 1) : Set (Fin n →₀ ℕ)) =
            leadingMonomials (degRevLex (σ := Fin n)) G := by
  dsimp only
  have hFrob := frobergConjecture_of_morenoSociasConjecture hMS
  refine (((morenoSociasConjecture_iff k).1 hMS n m d hd).and
    ((frobergConjecture_iff k).1 hFrob n m d hd)).mono fun F ⟨hWRL, hHilb⟩ G hG ↦ ?_
  set J := Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
    (seqIdeal F : Set (MvPolynomial (Fin n) k)))
  have hJ_hilb : hilbertSeries J = frobergSeries n d := by
    rw [← hHilb]
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) (isHomogeneous_seqIdeal F) t]
  have hmain := (lgbState_eq_minGenerators_of_le hnm d hWRL hJ_hilb).2
  rw [hmain, hG.leadingMonomials_eq_minGenerators]
  ext a
  simp [mem_minGeneratorsFinset, J]

end DegreeOfRegularity

section MacaulayBound

/-- The **Macaulay bound** `∑_{i=1}^m (d_i - 1) + 1` (`main.tex:488`). -/
def macaulayBound {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  (∑ i : Fin m, (d i - 1)) + 1

/-- For a constant degree tuple `d_i = c`, the Macaulay bound equals `m * (c - 1) + 1`. -/
theorem macaulayBound_const (m c : ℕ) :
    macaulayBound (fun _ : Fin m ↦ c) = m * (c - 1) + 1 := by
  simp [macaulayBound]

/-- Key weakly-revlex lemma: if `J ⊆ k[x_1, …, x_{n+1}]` is weakly reverse-lexicographic and its
Hilbert function is nondecreasing (`h_{R/J}(t) ≤ h_{R/J}(t + 1)` for all `t`), then no minimal
generator of `J` is divisible by the last variable `x_{n+1}`. -/
theorem not_last_dvd_minGenerator_of_hilbertFunction_mono {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin (n + 1)) k)} (hJ : IsWeaklyRevLex J)
    (hmono : ∀ t, hilbertFunction J t ≤ hilbertFunction J (t + 1))
    {r : Fin (n + 1) →₀ ℕ} (hr : r ∈ minGenerators (monomialExponents J)) :
    r (Fin.last n) = 0 := by
  classical
  have hJ_mon : IsMonomialIdeal J := (isWeaklyRevLex_iff.1 hJ).1
  have hJ_wrl := (isWeaklyRevLex_iff.1 hJ).2
  by_contra hpos
  have hr_pos : 0 < r (Fin.last n) := Nat.pos_iff_ne_zero.2 hpos
  have hdeg_pos : 0 < r.degree := by
    have hle : r (Fin.last n) ≤ r.degree := by
      rw [degree_eq_sum_univ]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last n))
    omega
  set t := r.degree - 1
  have hr_deg : r.degree = t + 1 := by omega
  let e : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1
  let r' : Fin (n + 1) →₀ ℕ := r - e
  have hr'_add : r' + e = r := by
    ext j
    simp only [r', e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj; omega
    · simp
  have hr'_deg : r'.degree = t := by
    have h1 := congrArg Finsupp.degree hr'_add
    rw [map_add, hr_deg] at h1
    have he_deg : e.degree = 1 := by simp [e]
    omega
  have hr'_notJ : r' ∉ monomialExponents J := by
    intro hmem
    have hr'_le : r' ≤ r := hr'_add ▸ le_self_add
    have hne : r' ≠ r := fun h ↦ by
      have := congrArg Finsupp.degree h
      omega
    exact hne ((mem_minGenerators_iff.1 hr).2 r' hmem hr'_le)
  let φ : (Fin (n + 1) →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun b ↦ b + e
  have hφ_inj : Function.Injective φ := fun b₁ b₂ h ↦ add_right_cancel h
  set U := (monomialsOfDegree (Fin (n + 1)) (t + 1)).filter fun a ↦ a ∉ monomialExponents J
  set S := (monomialsOfDegree (Fin (n + 1)) t).filter fun b ↦ b ∉ monomialExponents J
  have hU_card : U.card = hilbertFunction J (t + 1) := by
    rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon (t + 1)]
    have hset : {a : Fin (n + 1) →₀ ℕ | a.degree = t + 1 ∧ a ∉ monomialExponents J} =
        (U : Set _) := by
      ext a; simp [U, mem_monomialsOfDegree]
    rw [hset, Set.ncard_coe_finset]
  have hS_card : S.card = hilbertFunction J t := by
    rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon t]
    have hset : {b : Fin (n + 1) →₀ ℕ | b.degree = t ∧ b ∉ monomialExponents J} =
        (S : Set _) := by
      ext b; simp [S, mem_monomialsOfDegree]
    rw [hset, Set.ncard_coe_finset]
  have hU_sub : U ⊆ S.image φ := by
    intro a ha
    rw [Finset.mem_filter, mem_monomialsOfDegree] at ha
    have ha_last : 0 < a (Fin.last n) := by
      by_contra h0
      have ha0 : a (Fin.last n) = 0 := Nat.eq_zero_of_le_zero (not_lt.1 h0)
      have hlt : (degRevLex (σ := Fin (n + 1))).toSyn r <
          (degRevLex (σ := Fin (n + 1))).toSyn a :=
        degRevLex_lt_of_last_lt (σ := Fin (n + 1)) (hr_deg.trans ha.1.symm)
          (fun j ↦ Fin.le_last j) (by omega)
      exact ha.2 (hJ_wrl r hr a (ha.1.trans hr_deg.symm) hlt)
    let b := a - e
    have hb_add : b + e = a := by
      ext j
      simp only [b, e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · simp
    have hb_deg : b.degree = t := by
      have h1 := congrArg Finsupp.degree hb_add
      rw [map_add, ha.1] at h1
      have he_deg : e.degree = 1 := by simp [e]
      omega
    have hb_notJ : b ∉ monomialExponents J := fun hbJ ↦
      ha.2 (monomialExponents_upward_closed hbJ (hb_add ▸ le_self_add))
    exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨mem_monomialsOfDegree.2 hb_deg, hb_notJ⟩,
      hb_add⟩
  have hU_ssub : U ⊂ S.image φ := by
    rw [Finset.ssubset_iff_of_subset hU_sub]
    refine ⟨r, Finset.mem_image.2 ⟨r',
      Finset.mem_filter.2 ⟨mem_monomialsOfDegree.2 hr'_deg, hr'_notJ⟩, hr'_add⟩, ?_⟩
    rw [Finset.mem_filter]
    intro h
    exact h.2 (mem_minGenerators_iff.1 hr).1
  have hlt := Finset.card_lt_card hU_ssub
  rw [Finset.card_image_of_injective S hφ_inj, hU_card, hS_card] at hlt
  have hle := hmono t
  omega

private theorem mapDomain_castSucc_degree {n : ℕ} (a : Fin n →₀ ℕ) :
    (a.mapDomain Fin.castSucc).degree = a.degree := by
  change (a.mapDomain Fin.castSucc).sum (fun _ x ↦ x) = a.sum (fun _ x ↦ x)
  exact Finsupp.sum_mapDomain_index_inj (Fin.castSucc_injective n)

private theorem degRevLex_lt_mapDomain_castSucc {n : ℕ} {a b : Fin n →₀ ℕ}
    (hdeg : a.degree = b.degree)
    (hlt : (degRevLex (σ := Fin n)).toSyn a < (degRevLex (σ := Fin n)).toSyn b) :
    (degRevLex (σ := Fin (n + 1))).toSyn (a.mapDomain Fin.castSucc) <
      (degRevLex (σ := Fin (n + 1))).toSyn (b.mapDomain Fin.castSucc) := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists] at hlt ⊢
  rcases hlt with hdeg_lt | ⟨_, i, hi_eq, hi_lt⟩
  · exact absurd hdeg hdeg_lt.ne
  · refine Or.inr ⟨by simp [hdeg], i.castSucc, fun j hj ↦ ?_, ?_⟩
    · revert hj
      refine Fin.lastCases (fun _ ↦ ?_) (fun j' hj ↦ ?_) j
      · have hnot : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
          rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk
        simp [Finsupp.mapDomain_of_notMem_range _ _ hnot]
      · have hlt' : i < j' := Fin.castSucc_lt_castSucc_iff.1 hj
        simpa [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)] using hi_eq j' hlt'
    · simpa [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)] using hi_lt

private theorem comap_mapDomain_castSucc {n : ℕ} (a : Fin n →₀ ℕ) :
    (a.mapDomain Fin.castSucc).comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = a := by
  ext i
  rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)]

private theorem mapDomain_comap_castSucc {n : ℕ} {a : Fin (n + 1) →₀ ℕ}
    (hlast : a (Fin.last n) = 0) :
    (a.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn).mapDomain Fin.castSucc = a := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hnot : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
      rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, hlast]
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), Finsupp.comapDomain_apply]

/-- Dropping the last variable from a weakly reverse-lexicographic monomial ideal `J` in `n + 1`
variables whose minimal generators do not involve `x_{n+1}` produces a weakly reverse-lexicographic
monomial ideal `J'` in `n` variables with the same generator degrees and
`hilbertSeries J' = (1 - z) * hilbertSeries J`. -/
private theorem exists_dropLast_isWeaklyRevLex {k : Type*} [Field k] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin (n + 1)) k)} (hJ : IsWeaklyRevLex J)
    (hlast : ∀ r ∈ minGenerators (monomialExponents J), r (Fin.last n) = 0) :
    ∃ J' : Ideal (MvPolynomial (Fin n) k),
      IsWeaklyRevLex J' ∧
      hilbertSeries J' = (1 - PowerSeries.X) * hilbertSeries J ∧
      ∀ r ∈ minGenerators (monomialExponents J),
        ∃ r' ∈ minGenerators (monomialExponents J'), r'.degree = r.degree := by
  classical
  have hJ_mon : IsMonomialIdeal J := (isWeaklyRevLex_iff.1 hJ).1
  have hJ_wrl := (isWeaklyRevLex_iff.1 hJ).2
  let proj : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) :=
    fun a ↦ a.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
  let G' : Set (Fin n →₀ ℕ) := proj '' minGenerators (monomialExponents J)
  let J' : Ideal (MvPolynomial (Fin n) k) := monomialIdeal k G'
  have hG'_antichain : ∀ a ∈ G', ∀ b ∈ G', b ≤ a → b = a := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ hle
    have hs_le_r : s ≤ r := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [hlast s hs]; exact Nat.zero_le _
      · exact hle i
    have hsr : s = r := (mem_minGenerators_iff.1 hr).2 s (mem_minGenerators_iff.1 hs).1 hs_le_r
    rw [hsr]
  have hmin_J' : minGenerators (monomialExponents J') = G' :=
    minGenerators_monomialIdeal_of_antichain hG'_antichain
  have hmem_iff : ∀ a : Fin (n + 1) →₀ ℕ,
      a ∈ monomialExponents J ↔ proj a ∈ monomialExponents J' := by
    intro a
    rw [mem_monomialExponents_monomialIdeal]
    constructor
    · intro ha
      obtain ⟨r, hr, hra⟩ := exists_mem_minGenerators_le ha
      refine ⟨proj r, ⟨r, hr, rfl⟩, fun i ↦ hra i.castSucc⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, hle⟩
      have hra : r ≤ a := by
        intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [hlast r hr]; exact Nat.zero_le _
        · exact hle i
      exact monomialExponents_upward_closed (mem_minGenerators_iff.1 hr).1 hra
  have hJ'_wrl : IsWeaklyRevLex J' := by
    rw [isWeaklyRevLex_iff]
    refine ⟨isMonomialIdeal_monomialIdeal G', ?_⟩
    rw [hmin_J']
    rintro _ ⟨r, hr, rfl⟩ s' hdeg hlt
    have hr_map : (proj r).mapDomain Fin.castSucc = r := mapDomain_comap_castSucc (hlast r hr)
    have hdeg_r : (proj r).degree = r.degree := by
      rw [← mapDomain_castSucc_degree (proj r), hr_map]
    have hlt_lift : (degRevLex (σ := Fin (n + 1))).toSyn r <
        (degRevLex (σ := Fin (n + 1))).toSyn (s'.mapDomain Fin.castSucc) := by
      rw [← hr_map]
      exact degRevLex_lt_mapDomain_castSucc hdeg.symm hlt
    have hdeg_lift : (s'.mapDomain Fin.castSucc).degree = r.degree := by
      rw [mapDomain_castSucc_degree, hdeg, hdeg_r]
    have hs_in_J : s'.mapDomain Fin.castSucc ∈ monomialExponents J :=
      hJ_wrl r hr (s'.mapDomain Fin.castSucc) hdeg_lift hlt_lift
    have hs_in_J' := (hmem_iff (s'.mapDomain Fin.castSucc)).1 hs_in_J
    dsimp only [proj] at hs_in_J'
    rwa [comap_mapDomain_castSucc] at hs_in_J'
  have hJ'_hilb : hilbertSeries J' = (1 - PowerSeries.X) * hilbertSeries J := by
    ext t
    rw [coeff_hilbertSeries, sub_mul, one_mul, map_sub, coeff_hilbertSeries]
    cases t with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, sub_zero]
      congr 1
      rw [hilbertFunction_isMonomialIdeal_eq_ncard (isMonomialIdeal_monomialIdeal G') 0,
        hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon 0]
      have h0_iff : (0 : Fin (n + 1) →₀ ℕ) ∈ monomialExponents J ↔
          (0 : Fin n →₀ ℕ) ∈ monomialExponents J' := by
        simpa [proj] using hmem_iff 0
      by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ monomialExponents J
      · have h0' : (0 : Fin n →₀ ℕ) ∈ monomialExponents J' := h0_iff.1 h0
        have he1 : {a : Fin n →₀ ℕ | a.degree = 0 ∧ a ∉ monomialExponents J'} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hd; rw [(Finsupp.degree_eq_zero_iff a).1 hd]; exact h0'
        have he2 : {a : Fin (n + 1) →₀ ℕ | a.degree = 0 ∧ a ∉ monomialExponents J} = ∅ := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hd; rw [(Finsupp.degree_eq_zero_iff a).1 hd]; exact h0
        rw [he1, he2, Set.ncard_empty, Set.ncard_empty]
      · have h0' : (0 : Fin n →₀ ℕ) ∉ monomialExponents J' := fun h ↦ h0 (h0_iff.2 h)
        have he1 : {a : Fin n →₀ ℕ | a.degree = 0 ∧ a ∉ monomialExponents J'} = {0} := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hd, _⟩; exact (Finsupp.degree_eq_zero_iff a).1 hd
          · rintro rfl; exact ⟨by simp, h0'⟩
        have he2 : {a : Fin (n + 1) →₀ ℕ | a.degree = 0 ∧ a ∉ monomialExponents J} = {0} := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hd, _⟩; exact (Finsupp.degree_eq_zero_iff a).1 hd
          · rintro rfl; exact ⟨by simp, h0⟩
        rw [he1, he2, Set.ncard_singleton, Set.ncard_singleton]
    | succ t =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_hilbertSeries]
      suffices hnat :
          hilbertFunction J (t + 1) = hilbertFunction J' (t + 1) + hilbertFunction J t by
        omega
      set U := (monomialsOfDegree (Fin (n + 1)) (t + 1)).filter fun a ↦ a ∉ monomialExponents J
      set U' := (monomialsOfDegree (Fin n) (t + 1)).filter fun a ↦ a ∉ monomialExponents J'
      set V := (monomialsOfDegree (Fin (n + 1)) t).filter fun a ↦ a ∉ monomialExponents J
      have hU_card : U.card = hilbertFunction J (t + 1) := by
        rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon (t + 1)]
        have hs : {a : Fin (n + 1) →₀ ℕ | a.degree = t + 1 ∧ a ∉ monomialExponents J} =
            (U : Set _) := by ext a; simp [U, mem_monomialsOfDegree]
        rw [hs, Set.ncard_coe_finset]
      have hU'_card : U'.card = hilbertFunction J' (t + 1) := by
        rw [hilbertFunction_isMonomialIdeal_eq_ncard (isMonomialIdeal_monomialIdeal G') (t + 1)]
        have hs : {a : Fin n →₀ ℕ | a.degree = t + 1 ∧ a ∉ monomialExponents J'} =
            (U' : Set _) := by ext a; simp [U', mem_monomialsOfDegree]
        rw [hs, Set.ncard_coe_finset]
      have hV_card : V.card = hilbertFunction J t := by
        rw [hilbertFunction_isMonomialIdeal_eq_ncard hJ_mon t]
        have hs : {a : Fin (n + 1) →₀ ℕ | a.degree = t ∧ a ∉ monomialExponents J} =
            (V : Set _) := by ext a; simp [V, mem_monomialsOfDegree]
        rw [hs, Set.ncard_coe_finset]
      let e : Fin (n + 1) →₀ ℕ := Finsupp.single (Fin.last n) 1
      have hproj_add_e : ∀ b : Fin (n + 1) →₀ ℕ, proj (b + e) = proj b := by
        intro b; ext i
        simp [proj, e, Finsupp.comapDomain_apply, Finsupp.add_apply]
      have hsplit : U = U'.image (Finsupp.mapDomain Fin.castSucc) ∪ V.image (fun b ↦ b + e) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_image, U, U', V, Finset.mem_filter,
          mem_monomialsOfDegree]
        constructor
        · rintro ⟨hadeg, haNotJ⟩
          by_cases ha0 : a (Fin.last n) = 0
          · left
            refine ⟨proj a, ⟨?_, fun h ↦ haNotJ ((hmem_iff a).2 h)⟩, mapDomain_comap_castSucc ha0⟩
            rw [← mapDomain_castSucc_degree (proj a), mapDomain_comap_castSucc ha0, hadeg]
          · right
            let b := a - e
            have hb_add : b + e = a := by
              ext j
              simp only [b, e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hj
              · subst hj; omega
              · simp
            have hb_deg : b.degree = t := by
              have h1 := congrArg Finsupp.degree hb_add
              rw [map_add, hadeg] at h1
              have he_deg : e.degree = 1 := by simp [e]
              omega
            refine ⟨b, ⟨hb_deg, fun hbJ ↦ haNotJ ?_⟩, hb_add⟩
            rw [hmem_iff, ← hb_add, hproj_add_e]
            exact (hmem_iff b).1 hbJ
        · rintro (⟨a', ⟨ha'deg, ha'NotJ'⟩, rfl⟩ | ⟨b, ⟨hbdeg, hbNotJ⟩, rfl⟩)
          · refine ⟨by rw [mapDomain_castSucc_degree, ha'deg], fun h ↦ ha'NotJ' ?_⟩
            have h' := (hmem_iff (a'.mapDomain Fin.castSucc)).1 h
            dsimp only [proj] at h'
            rwa [comap_mapDomain_castSucc] at h'
          · refine ⟨by rw [map_add, hbdeg]; simp [e], fun h ↦ hbNotJ ?_⟩
            rw [hmem_iff, ← hproj_add_e b]
            exact (hmem_iff (b + e)).1 h
      have hdisj : Disjoint (U'.image (Finsupp.mapDomain Fin.castSucc))
          (V.image (fun b ↦ b + e)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 ha1
        obtain ⟨b, _, hba⟩ := Finset.mem_image.1 ha2
        have hval := congrArg (fun x : Fin (n + 1) →₀ ℕ ↦ x (Fin.last n)) hba
        have hnot : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
          rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last k hk
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot] at hval
        simp [e, Finsupp.add_apply] at hval
      rw [← hU_card, ← hU'_card, ← hV_card, hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Finsupp.mapDomain_injective (Fin.castSucc_injective n)),
        Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ add_right_cancel h)]
  refine ⟨J', hJ'_wrl, hJ'_hilb, fun r hr ↦ ?_⟩
  refine ⟨proj r, hmin_J'.symm ▸ ⟨r, hr, rfl⟩, ?_⟩
  rw [← mapDomain_castSucc_degree (proj r), mapDomain_comap_castSucc (hlast r hr)]

private theorem coeff_frobergSeries_nonneg_of_le {n m : ℕ} (hmn : m ≤ n) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) (t : ℕ) :
    0 ≤ PowerSeries.coeff t (frobergSeries n d) := by
  rcases hmn.lt_or_eq with hlt | rfl
  · rw [frobergSeries_eq_raw_of_le hlt.le d hd]
    exact (coeff_frobergRawSeries_pos_of_lt hlt d hd t).le
  · rw [frobergSeries_eq_raw_of_le le_rfl d hd,
      frobergRawSeries_eq_prod_geomSum_mul_invOneSubX le_rfl d, Nat.sub_self, pow_zero, mul_one]
    by_cases ht : t ≤ ∑ i, (d i - 1)
    · exact ((coeff_prod_geomSum d hd).1 t ht).le
    · rw [(coeff_prod_geomSum d hd).2 t (not_le.1 ht)]

/-- **Section 4.2 Macaulay Bound (`main.tex:482-492`)**: for any `m ≤ n`, positive degrees
`d_1, …, d_m`, and weakly reverse-lexicographic monomial ideal `J ⊆ k[x_1, …, x_n]` with
`hilbertSeries J = frobergSeries n d`, every minimal generator of `J` has degree at most the
Macaulay bound `∑_{i=1}^m (d_i - 1) + 1`. -/
theorem degree_le_macaulayBound_of_isWeaklyRevLex {k : Type*} [Field k] {n m : ℕ} (hmn : m ≤ n)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : IsWeaklyRevLex J) (hH : hilbertSeries J = frobergSeries n d)
    {r : Fin n →₀ ℕ} (hr : r ∈ minGenerators (monomialExponents J)) :
    r.degree ≤ macaulayBound d := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction s with
  | zero =>
    have hD0 : hilbertFunction J (macaulayBound d) = 0 := by
      have hc : (hilbertFunction J (macaulayBound d) : ℤ) =
          PowerSeries.coeff (macaulayBound d) (frobergSeries m d) := by
        rw [← coeff_hilbertSeries, hH, Nat.add_zero]
      rw [frobergSeries_eq_raw_of_le le_rfl d hd,
        frobergRawSeries_eq_prod_geomSum_mul_invOneSubX le_rfl d, Nat.sub_self, pow_zero,
        mul_one] at hc
      have hz := (coeff_prod_geomSum d hd).2 (macaulayBound d)
        (by unfold macaulayBound; omega)
      rw [hz] at hc
      exact Int.ofNat.inj hc
    exact degree_le_of_hilbertFunction_eq_zero (isWeaklyRevLex_iff.1 hJ).1 hD0 hr
  | succ s ih =>
    have hlt : m < m + (s + 1) := by omega
    have hstep_frob : (1 - PowerSeries.X) * frobergSeries (m + (s + 1)) d =
        frobergSeries (m + s) d := by
      have h := one_sub_X_mul_frobergSeries_of_lt hlt d hd
      have hsub : m + (s + 1) - 1 = m + s := by omega
      rwa [hsub] at h
    have hmono : ∀ t, hilbertFunction J t ≤ hilbertFunction J (t + 1) := by
      intro t
      have hmul : (1 - PowerSeries.X) * hilbertSeries J = frobergSeries (m + s) d := by
        rw [hH, hstep_frob]
      have hc := congrArg (PowerSeries.coeff (t + 1)) hmul
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_hilbertSeries,
        coeff_hilbertSeries] at hc
      have hnn := coeff_frobergSeries_nonneg_of_le (Nat.le_add_right m s) d hd (t + 1)
      omega
    have hlast : ∀ a ∈ minGenerators (monomialExponents J), a (Fin.last (m + s)) = 0 :=
      fun a ha ↦ not_last_dvd_minGenerator_of_hilbertFunction_mono hJ hmono ha
    obtain ⟨J', hJ'_wrl, hJ'_hilb, hdeg_eq⟩ := exists_dropLast_isWeaklyRevLex hJ hlast
    have hJ'_frob : hilbertSeries J' = frobergSeries (m + s) d := by
      rw [hJ'_hilb, hH, hstep_frob]
    obtain ⟨r', hr', hr'deg⟩ := hdeg_eq r hr
    rw [← hr'deg]
    exact ih hJ'_wrl hJ'_frob hr'

/-- **Section 4.2 termination for `LGB` (`main.tex:486-492`)**: when `m ≤ n` (in particular
`n > m`), for any weakly reverse-lexicographic ideal `J` with Fröberg Hilbert series, running `LGB`
up to the Macaulay bound `D = macaulayBound d` recovers all minimal generators of `J`. -/
theorem lgbState_eq_minGenerators_of_gt {k : Type*} [Field k] {n m : ℕ} (hmn : m ≤ n)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) {J : Ideal (MvPolynomial (Fin n) k)}
    (hJ : IsWeaklyRevLex J) (hH : hilbertSeries J = frobergSeries n d) :
    lgbState n (frobergSeries n d) (macaulayBound d + 1) =
      minGeneratorsFinset (monomialExponents J) := by
  rw [← hH, lgbState_eq_minGenerators_lt hJ (macaulayBound d + 1)]
  refine Finset.filter_true_of_mem fun a ha ↦ ?_
  have hle := degree_le_macaulayBound_of_isWeaklyRevLex hmn d hd hJ hH
    (mem_minGeneratorsFinset.1 ha)
  omega

/-- **Section 4.2 (generic sequence form)**: under the Moreno–Socías conjecture over an infinite
field `k`, when `n > m` (and in fact for all `m ≤ n`), running `LGB` up to the Macaulay bound
recovers the leading monomials of every minimal `degRevLex` Gröbner basis of a generic sequence
`F`. -/
theorem lgbState_eq_leadingMonomials_generic_of_gt {k : Type*} [Field k] [Infinite k]
    (hMS : MorenoSociasConjecture k) {n m : ℕ} (hmn : m ≤ n) (d : Fin m → ℕ)
    (hd : ∀ i, 0 < d i) :
    HoldsGenerically (k := k) (n := n) (d := d) fun F ↦
      ∀ G : Set (MvPolynomial (Fin n) k),
        IsMinimalGroebnerBasis (degRevLex (σ := Fin n)) G (seqIdeal F) →
          (lgbState n (frobergSeries n d) (macaulayBound d + 1) : Set (Fin n →₀ ℕ)) =
            leadingMonomials (degRevLex (σ := Fin n)) G := by
  have hFrob := frobergConjecture_of_morenoSociasConjecture hMS
  refine (((morenoSociasConjecture_iff k).1 hMS n m d hd).and
    ((frobergConjecture_iff k).1 hFrob n m d hd)).mono fun F ⟨hWRL, hHilb⟩ G hG ↦ ?_
  set J := Ideal.span ((degRevLex (σ := Fin n)).leadingTerm ''
    (seqIdeal F : Set (MvPolynomial (Fin n) k)))
  have hJ_hilb : hilbertSeries J = frobergSeries n d := by
    rw [← hHilb]
    ext t
    rw [coeff_hilbertSeries, coeff_hilbertSeries,
      hilbertFunction_span_leadingTerm (degRevLex (σ := Fin n)) (isHomogeneous_seqIdeal F) t]
  have hmain := lgbState_eq_minGenerators_of_gt hmn d hd hWRL hJ_hilb
  rw [hmain, hG.leadingMonomials_eq_minGenerators]
  ext a
  simp [mem_minGeneratorsFinset, J]

end MacaulayBound

end Papers.arxiv_2505_10246
