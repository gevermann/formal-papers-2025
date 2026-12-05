module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Wang, Tuvi Etzion, Denis S. Krotov,
   Minjia Shi, "Maximum Size $t$-Intersecting Families and Anticodes", arXiv:2503.15116,
   https://arxiv.org/abs/2503.15116, DOI: https://doi.org/10.37236/14074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15116.Defs
public import PaperLib.Combinatorics.SetFamily.Wilson

import PaperLib.Combinatorics.SetFamily.WilsonRigidity
import PaperLib.InformationTheory.Coding.FullWeightIntersection

/-!
# Section 1: Introduction — Wilson EKR, Code–Anticode Bound, and Full-Weight Word Intersection

Formalization of Section 1 of Xuan Wang, Tuvi Etzion, Denis S. Krotov,
and Minjia Shi, *Maximum Size $t$-Intersecting Families and Anticodes* (`arXiv:2503.15116`,
`main.tex`, lines 207–360), proved under standard Lean axioms:

1. **Wilson's exact $t$-intersecting Erdős–Ko–Rado theorem**: upper bound, attainment by trivial
   $t$-stars `Finset.trivialIntersectingStar`, strict uniqueness above `(t + 1) * (k - t + 1)`, and
   existence of a distinct nontrivially $t$-intersecting extremal family at the threshold
   (`Papers.arxiv_2503_15116.wilson_ekr_bound_and_uniqueness`).
2. **Delsarte–Etzion constant-weight code–anticode bound and diameter perfection**: over
   `Fin n → ZMod q`, the minimum-distance form
   (`Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound`), the `Set.hammingMinDist`
   form (`Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound_hammingMinDist`), and
   the `IsCWCode` / `IsCWAnticode` bound with equality characterization via
   `IsDiameterPerfectCWCode` and `IsMaxSizeCWAnticode`
   (`Papers.arxiv_2503_15116.delsarte_etzion_isCWCode_bound_and_equality`).
3. **Full-weight ($k = n$) word $t$-intersection dichotomy**:
   counterexamples at `(t, q, n) = (15, 16, 17)` and `(15, 3, 16)` together with the sharp repaired
   dichotomy (`Papers.arxiv_2503_15116.thm_FFintersect_repaired`) showing that for `2 ≤ t`,
   `3 ≤ q`, and `t + 2 ≤ n`, a maximum-size word $t$-intersecting code in
   `weightShell (Fin n) (ZMod q) n` has size `(q - 1) ^ (n - t)` iff `t + 2 ≤ q`.
4. **Full-weight ($k = n$) Frankl–Tokushige / Ahlswede–Khachatrian bound**: counterexample at
`(t, q, n) = (2, 3, 4)` and the sharp repaired
   theorem (`Papers.arxiv_2503_15116.thm_bestFrankl_repaired`).
5. **Unrestricted anticode bound of diameter $n - t$**:
   `Papers.arxiv_2503_15116.max_anticode_unrestricted_sub` on `Fin n → ZMod q`.
6. **Joint `[Nontrivial]` non-vacuity witness**:
   `Papers.arxiv_2503_15116.section_one_joint_nonvacuity_witness`.

## Main declarations

- `Papers.arxiv_2503_15116.wilson_ekr_bound_and_uniqueness`
- `Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound`,
  `Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound_hammingMinDist`,
  `Papers.arxiv_2503_15116.delsarte_etzion_isCWCode_bound_and_equality`
- `Papers.arxiv_2503_15116.not_thm_FFintersect_at_q_eq_t_add_one`,
  `Papers.arxiv_2503_15116.not_thm_FFintersect_only_if_n_eq_t_add_one`,
  `Papers.arxiv_2503_15116.thm_FFintersect_repaired`
- `Papers.arxiv_2503_15116.not_thm_bestFrankl_at_q_eq_t_add_one`,
  `Papers.arxiv_2503_15116.thm_bestFrankl_repaired`
- `Papers.arxiv_2503_15116.max_anticode_unrestricted_sub`
- `Papers.arxiv_2503_15116.section_one_joint_nonvacuity_witness`

## Source correspondence

- `main.tex`:
  - `\label{thm:Wilson}` (lines 222–228):
    `Papers.arxiv_2503_15116.wilson_ekr_bound_and_uniqueness`.
  - `\label{thm:code-anticode}` and `\label{eq:code_anti_bound}` (lines 278–292):
    `Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound`,
    `Papers.arxiv_2503_15116.delsarte_etzion_cw_code_anticode_bound_hammingMinDist`,
    `Papers.arxiv_2503_15116.delsarte_etzion_isCWCode_bound_and_equality`.
  - `\label{thm:FFintersect}` (lines 324–330):
    `Papers.arxiv_2503_15116.not_thm_FFintersect_at_q_eq_t_add_one`,
    `Papers.arxiv_2503_15116.not_thm_FFintersect_only_if_n_eq_t_add_one`,
    `Papers.arxiv_2503_15116.thm_FFintersect_repaired`.
  - `\label{thm:bestFrankl}` (lines 332–338):
    `Papers.arxiv_2503_15116.not_thm_bestFrankl_at_q_eq_t_add_one`,
    `Papers.arxiv_2503_15116.thm_bestFrankl_repaired`.
  - `\label{cor:max_ant_nr}` (lines 342–345):
    `Papers.arxiv_2503_15116.max_anticode_unrestricted_sub`.

## Formalization Notes

1. `\label{thm:FFintersect}` (`arXiv:2503.15116`, `main.tex`, lines 324–330): writes `q ≥ t + 1`
   instead of `q ≥ t + 2` (nowhere-zero words of weight `n` over `ZMod q` use only the `q - 1`
   nonzero symbols, so the Frankl–Füredi alphabet threshold is `q - 1 ≥ t + 1`) and omits
   `n ≥ t + 2` for the `→` direction. Under the standing assumptions `q > 2` and `15 ≤ t ≤ n`, the
   `←` direction fails at `(t, q, n) = (15, 16, 17)` (`not_thm_FFintersect_at_q_eq_t_add_one`) and
   the `→` direction fails at `(t, q, n) = (15, 3, 16)`
   (`not_thm_FFintersect_only_if_n_eq_t_add_one`); repaired for `2 ≤ t`, `3 ≤ q`, and `t + 2 ≤ n`
   as `#F = (q - 1) ^ (n - t) ↔ t + 2 ≤ q` (`thm_FFintersect_repaired`).
2. `\label{thm:bestFrankl}` (`arXiv:2503.15116`, `main.tex`, lines 332–338): similarly writes
   `q ≥ t + 1` instead of `q ≥ t + 2` for full-weight `(t, n)_q`-intersecting families. Under the
   standing assumptions `q > 2` and `t ≤ n`, the bound fails at `(t, q, n) = (2, 3, 4)`
   (`not_thm_bestFrankl_at_q_eq_t_add_one`); repaired under `t ≤ n`, `2 ≤ q`, and
   `t ≤ 1 ∨ q ≤ 2 ∨ n ≤ t + 1 ∨ t + 2 ≤ q` (`thm_bestFrankl_repaired`).
-/

public section

namespace Papers.arxiv_2503_15116

open Finset TauCeti InformationTheory

/-! ### 1. Wilson's exact $t$-intersecting Erdős–Ko–Rado theorem -/

section Wilson

/-- **Wilson's Exact $t$-Intersecting Erdős–Ko–Rado Theorem**: for `t ≤ k` and
`(t + 1) * (k - t + 1) ≤ Fintype.card α`:
1. every `k`-sized `t`-intersecting family `ℱ` satisfies `#ℱ ≤ (Fintype.card α - t).choose (k - t)`;
2. every trivial `t`-star `Finset.trivialIntersectingStar T k` (`#T = t`, and such a `T` exists) is
   `k`-sized, `t`-intersecting, and attains
   `#(trivialIntersectingStar T k) = (Fintype.card α - t).choose (k - t)`;
3. when `(t + 1) * (k - t + 1) < Fintype.card α`, equality holds iff
   `ℱ = Finset.trivialIntersectingStar T k` for some `t`-subset `T`;
4. when `1 ≤ t < k` and `Fintype.card α = (t + 1) * (k - t + 1)`, there exists a `k`-sized
   nontrivially `t`-intersecting family of the same size distinct from every trivial `t`-star. -/
theorem wilson_ekr_bound_and_uniqueness {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ}
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) ≤ Fintype.card α) :
    (∀ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized k → (ℱ : Set (Finset α)).IsTIntersecting t →
      #ℱ ≤ (Fintype.card α - t).choose (k - t)) ∧
    ((∃ T : Finset α, #T = t) ∧
      ∀ T : Finset α, #T = t →
        (Finset.trivialIntersectingStar T k : Set (Finset α)).Sized k ∧
        (Finset.trivialIntersectingStar T k : Set (Finset α)).IsTIntersecting t ∧
        #(Finset.trivialIntersectingStar T k) = (Fintype.card α - t).choose (k - t)) ∧
    ((t + 1) * (k - t + 1) < Fintype.card α →
      ∀ ℱ : Finset (Finset α),
        (ℱ : Set (Finset α)).Sized k → (ℱ : Set (Finset α)).IsTIntersecting t →
        (#ℱ = (Fintype.card α - t).choose (k - t) ↔
          ∃ T : Finset α, #T = t ∧ ℱ = Finset.trivialIntersectingStar T k)) ∧
    (1 ≤ t → t < k → Fintype.card α = (t + 1) * (k - t + 1) →
      ∃ ℱ : Finset (Finset α),
        (ℱ : Set (Finset α)).Sized k ∧
        ℱ.IsNontriviallyTIntersecting t ∧
        #ℱ = (Fintype.card α - t).choose (k - t) ∧
        ∀ T : Finset α, #T = t → ℱ ≠ Finset.trivialIntersectingStar T k) := by
  have htn : t ≤ Fintype.card α := by
    have h1 : t + 1 ≤ (t + 1) * (k - t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  refine ⟨fun ℱ hsz hint ↦ Finset.card_le_choose_sub_of_sized_isTIntersecting htk hn hsz hint,
    ⟨?_, fun T hT ↦ ?_⟩, fun hn_lt ℱ hsz hint ↦ ?_, fun ht1 htk_lt heq ↦ ?_⟩
  · obtain ⟨T, -, hT⟩ := (Finset.univ : Finset α).exists_subset_card_eq (by simpa using htn)
    exact ⟨T, hT⟩
  · exact ⟨Finset.sized_trivialIntersectingStar T k,
      (Finset.isTriviallyTIntersecting_trivialIntersectingStar hT k).isTIntersecting,
      Finset.card_trivialIntersectingStar hT htk⟩
  · exact Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar htk hn_lt hsz hint
  · obtain ⟨ℱ, hsz, hnt, hcard⟩ :=
      Finset.exists_sized_isNontriviallyTIntersecting_eq_choose_sub ht1 htk_lt heq
    refine ⟨ℱ, hsz, hnt, hcard, fun T hT hEq ↦ hnt.not_isTriviallyTIntersecting ?_⟩
    rw [hEq]
    exact Finset.isTriviallyTIntersecting_trivialIntersectingStar hT k

end Wilson

/-! ### 2. Delsarte–Etzion constant-weight code–anticode bound and diameter perfection -/

section CodeAnticode

/-- **Delsarte–Etzion Constant-Weight Code–Anticode Bound**: for `[NeZero q]`, any weight-`k`
code `C ⊆ Fin n → ZMod q` of minimum pairwise distance at least `d` and any weight-`k`
`(d - 1)`-anticode `A` satisfy `#C * #A ≤ n.choose k * (q - 1) ^ k`. -/
theorem delsarte_etzion_cw_code_anticode_bound {n q k d : ℕ} [NeZero q]
    {C A : Finset (Fin n → ZMod q)}
    (hCsub : C ⊆ weightShell (Fin n) (ZMod q) k)
    (hAsub : A ⊆ weightShell (Fin n) (ZMod q) k)
    (hCdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hAanti : IsAnticode A (d - 1)) :
    #C * #A ≤ n.choose k * (q - 1) ^ k := by
  simpa [Fintype.card_fin, ZMod.card] using
    PaperLib.InformationTheory.card_mul_card_le_choose_mul_pow hCsub hAsub hCdist hAanti

/-- **Delsarte–Etzion Constant-Weight Code–Anticode Bound (`Set.hammingMinDist` Form)**:
for `[NeZero q]`, any weight-`k` code `C ⊆ Fin n → ZMod q` and any weight-`k` anticode `A` of
diameter at most `(C : Set (Fin n → ZMod q)).hammingMinDist - 1` satisfy
`#C * #A ≤ n.choose k * (q - 1) ^ k`. -/
theorem delsarte_etzion_cw_code_anticode_bound_hammingMinDist {n q k : ℕ} [NeZero q]
    {C A : Finset (Fin n → ZMod q)}
    (hCsub : C ⊆ weightShell (Fin n) (ZMod q) k)
    (hAsub : A ⊆ weightShell (Fin n) (ZMod q) k)
    (hAanti : IsAnticode A ((C : Set (Fin n → ZMod q)).hammingMinDist - 1)) :
    #C * #A ≤ n.choose k * (q - 1) ^ k := by
  simpa [Fintype.card_fin, ZMod.card] using
    PaperLib.InformationTheory.card_mul_card_le_of_hammingMinDist hCsub hAsub hAanti

/-- **Delsarte–Etzion Bound and Diameter-Perfection Equality Criterion**: for `[NeZero q]`, any
constant-weight `(n, d, k)_q` code `C` (`IsCWCode C d k`) and any `(n, d - 1, k)_q` anticode `A`
(`IsCWAnticode A (d - 1) k`) satisfy `#C * #A ≤ n.choose k * (q - 1) ^ k`; moreover, when
`C.Nonempty`, equality `#C * #A = n.choose k * (q - 1) ^ k` holds if and only if `C` is a
diameter-perfect constant-weight code (`IsDiameterPerfectCWCode C d k`) and `A` is a maximum-size
anticode (`IsMaxSizeCWAnticode A (d - 1) k`). -/
theorem delsarte_etzion_isCWCode_bound_and_equality {n q k d : ℕ} [NeZero q]
    {C A : Finset (Fin n → ZMod q)}
    (hC : IsCWCode C d k) (hA : IsCWAnticode A (d - 1) k) :
    #C * #A ≤ n.choose k * (q - 1) ^ k ∧
      (C.Nonempty →
        (#C * #A = n.choose k * (q - 1) ^ k ↔
          IsDiameterPerfectCWCode C d k ∧ IsMaxSizeCWAnticode A (d - 1) k)) := by
  have hbound := delsarte_etzion_cw_code_anticode_bound hC.subset_weightShell
    hA.subset_weightShell hC.dist_ge hA.isAnticode
  refine ⟨hbound, fun hCne ↦ ⟨fun heq ↦ hC.isMaxSizeCWAnticode_of_eq hCne hA heq, ?_⟩⟩
  rintro ⟨hperf, hmax⟩
  obtain ⟨_, A₀, hA₀, heq₀⟩ := isDiameterPerfectCWCode_iff.mp hperf
  have hge : n.choose k * (q - 1) ^ k ≤ #C * #A :=
    heq₀ ▸ Nat.mul_le_mul_left #C (hmax.card_le hA₀)
  exact le_antisymm hbound hge

end CodeAnticode

/-! ### 3. Full-weight ($k = n$) word $t$-intersection dichotomy and counterexamples -/

section FullWeightHelpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one, ZMod.val_zero] at hv

private lemma exists_fixed_core_full_wordTIntersecting {n q t : ℕ} [NeZero q]
    (htn : t ≤ n) (hq : 2 ≤ q) :
    ∃ G : Finset (Fin n → ZMod q),
      G ⊆ weightShell (Fin n) (ZMod q) n ∧
      IsWordTIntersecting G t ∧
      #G = (q - 1) ^ (n - t) := by
  obtain ⟨T, -, hT⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using htn)
  let G : Finset (Fin n → ZMod q) :=
    (weightShell (Fin n) (ZMod q) n).filter fun x ↦ ∀ i ∈ T, x i = 1
  refine ⟨G, Finset.filter_subset _ _, isWordTIntersecting_iff.mpr fun x hx y hy ↦ ?_, ?_⟩
  · rw [Finset.mem_filter] at hx hy
    rw [nonzeroAgreeCount_def, ← hT]
    refine Finset.card_le_card fun i hi ↦ ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (hx.2 i hi).trans (hy.2 i hi).symm,
        (hx.2 i hi).symm ▸ zmod_one_ne_zero hq⟩
  · have hcard := card_filter_weightShell_fixed (ι := Fin n) (α := ZMod q) (k := n)
      T (fun _ ↦ 1) (fun _ _ ↦ zmod_one_ne_zero hq) (hT ▸ htn)
    rw [hT, Fintype.card_fin, ZMod.card, Nat.choose_self, one_mul] at hcard
    convert hcard

private lemma exists_max_wordTIntersecting_full (n q t : ℕ) [NeZero q] :
    ∃ F : Finset (Fin n → ZMod q),
      F ⊆ weightShell (Fin n) (ZMod q) n ∧
      IsWordTIntersecting F t ∧
      ∀ G : Finset (Fin n → ZMod q),
        G ⊆ weightShell (Fin n) (ZMod q) n →
        IsWordTIntersecting G t → #G ≤ #F := by
  classical
  let 𝒞 : Finset (Finset (Fin n → ZMod q)) :=
    (weightShell (Fin n) (ZMod q) n).powerset.filter fun G ↦ IsWordTIntersecting G t
  have hne : 𝒞.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isWordTIntersecting_empty t⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image 𝒞 Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  exact ⟨F, hF.1, hF.2, fun G hGsub hGt ↦
    hmax G (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hGsub, hGt⟩)⟩

end FullWeightHelpers

section FFintersect

/-- Counterexample to the `q ≥ t + 1` alphabet threshold in the full-weight Frankl–Füredi dichotomy
at `t = 15, q = 16, n = 17` (`2 < q` and `15 ≤ t ≤ n`): `15 + 1 ≤ 16` holds, yet every
maximum-size `(15, 17)_{16}`-intersecting family has cardinality strictly exceeding
`(16 - 1) ^ (17 - 15)`. -/
theorem not_thm_FFintersect_at_q_eq_t_add_one :
    (15 : ℕ) ≤ 15 ∧ 2 < 16 ∧ 15 + 1 ≤ 16 ∧
    ∃ F : Finset (Fin 17 → ZMod 16),
      F ⊆ weightShell (Fin 17) (ZMod 16) 17 ∧
      IsWordTIntersecting F 15 ∧
      (∀ G : Finset (Fin 17 → ZMod 16),
        G ⊆ weightShell (Fin 17) (ZMod 16) 17 →
        IsWordTIntersecting G 15 → #G ≤ #F) ∧
      (16 - 1) ^ (17 - 15) < #F ∧
      #F ≠ (16 - 1) ^ (17 - 15) := by
  obtain ⟨F, hFsub, hFt, hFmax⟩ := exists_max_wordTIntersecting_full 17 16 15
  obtain ⟨G, hGsub, hGt, hGgt⟩ := exists_isWordTIntersecting_full_gt_pow_sub
    (ι := Fin 17) (α := ZMod 16) (t := 15) (by decide) (by simp) (by simp) (by simp)
  simp only [Fintype.card_fin, ZMod.card] at hGgt
  have hFgt : (16 - 1) ^ (17 - 15) < #F := lt_of_lt_of_le hGgt (hFmax G hGsub hGt)
  exact ⟨le_rfl, by decide, by decide, F, hFsub, hFt, hFmax, hFgt, hFgt.ne'⟩

/-- Counterexample to the unguarded `→` direction of the full-weight Frankl–Füredi dichotomy at
`n = t + 1` (`t = 15, q = 3, n = 16`, with `2 < q` and `15 ≤ t ≤ n`): a maximum-size
`(15, 16)_3`-intersecting family has cardinality `2 = (3 - 1) ^ (16 - 15)`, yet `¬ (15 + 1 ≤ 3)`.
-/
theorem not_thm_FFintersect_only_if_n_eq_t_add_one :
    (15 : ℕ) ≤ 15 ∧ 2 < 3 ∧ ¬ (15 + 1 ≤ 3) ∧
    ∃ F : Finset (Fin 16 → ZMod 3),
      F ⊆ weightShell (Fin 16) (ZMod 3) 16 ∧
      IsWordTIntersecting F 15 ∧
      (∀ G : Finset (Fin 16 → ZMod 3),
        G ⊆ weightShell (Fin 16) (ZMod 3) 16 →
        IsWordTIntersecting G 15 → #G ≤ #F) ∧
      #F = (3 - 1) ^ (16 - 15) := by
  obtain ⟨F, hFsub, hFt, hFcard⟩ :=
    exists_fixed_core_full_wordTIntersecting (n := 16) (q := 3) (t := 15) (by decide) (by decide)
  refine ⟨le_rfl, by decide, by decide, F, hFsub, hFt, fun G hGsub hGt ↦ ?_, hFcard⟩
  have hle := card_le_pow_sub_of_isWordTIntersecting_full (ι := Fin 16) (α := ZMod 3)
    (t := 15) hGsub hGt (Or.inr (Or.inr (Or.inl (by simp))))
  simpa [Fintype.card_fin, ZMod.card, hFcard] using hle

/-- **Repaired Full-Weight Word $t$-Intersection Dichotomy (Frankl–Füredi / Frankl–Tokushige /
Ahlswede–Khachatrian)**: for `2 ≤ t` (in particular `15 ≤ t`), `3 ≤ q`, and `t + 2 ≤ n`, any
maximum-size word `t`-intersecting code `F` in `weightShell (Fin n) (ZMod q) n` has cardinality
`(q - 1) ^ (n - t)` if and only if `t + 2 ≤ q`. -/
theorem thm_FFintersect_repaired {n q t : ℕ} [NeZero q]
    (ht : 2 ≤ t) (hq : 3 ≤ q) (hn : t + 2 ≤ n)
    {F : Finset (Fin n → ZMod q)}
    (hFsub : F ⊆ weightShell (Fin n) (ZMod q) n)
    (hFt : IsWordTIntersecting F t)
    (hFmax : ∀ G : Finset (Fin n → ZMod q),
      G ⊆ weightShell (Fin n) (ZMod q) n →
      IsWordTIntersecting G t → #G ≤ #F) :
    #F = (q - 1) ^ (n - t) ↔ t + 2 ≤ q := by
  constructor
  · intro hFcard
    by_contra hnot
    have hqt : q ≤ t + 1 := by omega
    obtain ⟨G, hGsub, hGt, hGgt⟩ := exists_isWordTIntersecting_full_gt_pow_sub
      (ι := Fin n) (α := ZMod q) ht (by simpa [ZMod.card] using hq)
      (by simpa [ZMod.card] using hqt) (by simpa [Fintype.card_fin] using hn)
    simp only [Fintype.card_fin, ZMod.card] at hGgt
    rw [Fintype.card_fin] at hGsub
    have hGF := hFmax G hGsub hGt
    omega
  · intro htq
    have hle : #F ≤ (q - 1) ^ (n - t) := by
      have hFsub' : F ⊆ weightShell (Fin n) (ZMod q) (Fintype.card (Fin n)) := by
        simpa [Fintype.card_fin] using hFsub
      have hbound := card_le_pow_sub_of_isWordTIntersecting_full
        (ι := Fin n) (α := ZMod q) (t := t) hFsub' hFt
        (Or.inr (Or.inr (Or.inr (by simpa [ZMod.card] using htq))))
      simpa [Fintype.card_fin, ZMod.card] using hbound
    obtain ⟨G, hGsub, hGt, hGcard⟩ :=
      exists_fixed_core_full_wordTIntersecting (n := n) (q := q) (t := t) (by omega) (by omega)
    have hge := hGcard ▸ hFmax G hGsub hGt
    omega

end FFintersect

section BestFrankl

/-- Counterexample to the `q ≥ t + 1` full-weight bound at `t = 2, q = 3, n = 4` (`2 < q` and
`t ≤ n`): `2 + 1 ≤ 3` holds, yet every maximum-size `(2, 4)_3`-intersecting family has cardinality
strictly exceeding `(3 - 1) ^ (4 - 2) = 4`. -/
theorem not_thm_bestFrankl_at_q_eq_t_add_one :
    2 < 3 ∧ 2 + 1 ≤ 3 ∧
    ∃ F : Finset (Fin 4 → ZMod 3),
      F ⊆ weightShell (Fin 4) (ZMod 3) 4 ∧
      IsWordTIntersecting F 2 ∧
      (∀ G : Finset (Fin 4 → ZMod 3),
        G ⊆ weightShell (Fin 4) (ZMod 3) 4 →
        IsWordTIntersecting G 2 → #G ≤ #F) ∧
      (3 - 1) ^ (4 - 2) < #F ∧
      #F ≠ (3 - 1) ^ (4 - 2) := by
  obtain ⟨F, hFsub, hFt, hFmax⟩ := exists_max_wordTIntersecting_full 4 3 2
  obtain ⟨G, hGsub, hGt, hGgt⟩ := exists_isWordTIntersecting_full_gt_pow_sub
    (ι := Fin 4) (α := ZMod 3) (t := 2) le_rfl (by simp) (by simp) (by simp)
  simp only [Fintype.card_fin, ZMod.card] at hGgt
  rw [Fintype.card_fin] at hGsub
  have hFgt : (3 - 1) ^ (4 - 2) < #F := lt_of_lt_of_le hGgt (hFmax G hGsub hGt)
  exact ⟨by decide, by decide, F, hFsub, hFt, hFmax, hFgt, hFgt.ne'⟩

/-- **Repaired Full-Weight Word $t$-Intersection Bound (Frankl–Tokushige / Ahlswede–Khachatrian)**:
for `t ≤ n`, `2 ≤ q`, and `t ≤ 1 ∨ q ≤ 2 ∨ n ≤ t + 1 ∨ t + 2 ≤ q` (in particular `t + 2 ≤ q`),
every maximum-size word `t`-intersecting code `F` in `weightShell (Fin n) (ZMod q) n` has
cardinality `(q - 1) ^ (n - t)`. -/
theorem thm_bestFrankl_repaired {n q t : ℕ} [NeZero q]
    (htn : t ≤ n) (hq : 2 ≤ q) (hcond : t ≤ 1 ∨ q ≤ 2 ∨ n ≤ t + 1 ∨ t + 2 ≤ q)
    {F : Finset (Fin n → ZMod q)}
    (hFsub : F ⊆ weightShell (Fin n) (ZMod q) n)
    (hFt : IsWordTIntersecting F t)
    (hFmax : ∀ G : Finset (Fin n → ZMod q),
      G ⊆ weightShell (Fin n) (ZMod q) n →
      IsWordTIntersecting G t → #G ≤ #F) :
    #F = (q - 1) ^ (n - t) := by
  have hle : #F ≤ (q - 1) ^ (n - t) := by
    have hFsub' : F ⊆ weightShell (Fin n) (ZMod q) (Fintype.card (Fin n)) := by
      simpa [Fintype.card_fin] using hFsub
    have hbound := card_le_pow_sub_of_isWordTIntersecting_full (ι := Fin n) (α := ZMod q)
      (t := t) hFsub' hFt (by simpa [Fintype.card_fin, ZMod.card] using hcond)
    simpa [Fintype.card_fin, ZMod.card] using hbound
  obtain ⟨G, hGsub, hGt, hGcard⟩ := exists_fixed_core_full_wordTIntersecting htn hq
  have hge := hGcard ▸ hFmax G hGsub hGt
  omega

end BestFrankl

/-! ### 4. Unrestricted anticode bound of diameter $n - t$ -/

section UnrestrictedAnticode

/-- **Ahlswede–Khachatrian Unrestricted Anticode Bound (Diameter `n - t`)**: for `[NeZero q]`,
`t ≤ n`, and `t + 1 ≤ q`, the maximum size of an `(n - t)`-anticode in `Fin n → ZMod q` is
`q ^ (n - t)`. -/
theorem max_anticode_unrestricted_sub {n q t : ℕ} [NeZero q] (htn : t ≤ n) (htq : t + 1 ≤ q) :
    maxAnticodeCard (Fin n) (ZMod q) (n - t) = q ^ (n - t) := by
  simpa [Fintype.card_fin, ZMod.card] using
    PaperLib.InformationTheory.maxAnticodeCard_sub_eq_pow (ι := Fin n) (α := ZMod q) (t := t)
      (by simpa [Fintype.card_fin] using htn) (by simpa [ZMod.card] using htq)

end UnrestrictedAnticode

/-! ### 5. Joint `[Nontrivial]` non-vacuity witness -/

section Witnesses

private lemma max_fixed_core_full_wordTIntersecting {n q t : ℕ} [NeZero q]
    (htn : t ≤ n) (hq : 2 ≤ q) (hcond : t ≤ 1 ∨ q ≤ 2 ∨ n ≤ t + 1 ∨ t + 2 ≤ q)
    (T : Finset (Fin n)) (hT : #T = t) :
    let F : Finset (Fin n → ZMod q) :=
      (weightShell (Fin n) (ZMod q) n).filter fun x ↦ ∀ i ∈ T, x i = 1
    F ⊆ weightShell (Fin n) (ZMod q) n ∧
    IsWordTIntersecting F t ∧
    (∀ G : Finset (Fin n → ZMod q),
      G ⊆ weightShell (Fin n) (ZMod q) n →
      IsWordTIntersecting G t → #G ≤ #F) ∧
    #F = (q - 1) ^ (n - t) := by
  dsimp only
  let F : Finset (Fin n → ZMod q) :=
    (weightShell (Fin n) (ZMod q) n).filter fun x ↦ ∀ i ∈ T, x i = 1
  have hFsub : F ⊆ weightShell (Fin n) (ZMod q) n := Finset.filter_subset _ _
  have hFt : IsWordTIntersecting F t := isWordTIntersecting_iff.mpr fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    rw [nonzeroAgreeCount_def, ← hT]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (hx.2 i hi).trans (hy.2 i hi).symm,
        (hx.2 i hi).symm ▸ zmod_one_ne_zero hq⟩
  have hFcard : #F = (q - 1) ^ (n - t) := by
    have hcard := card_filter_weightShell_fixed (ι := Fin n) (α := ZMod q) (k := n)
      T (fun _ ↦ 1) (fun _ _ ↦ zmod_one_ne_zero hq) (hT ▸ htn)
    rw [hT, Fintype.card_fin, ZMod.card, Nat.choose_self, one_mul] at hcard
    convert hcard
  refine ⟨hFsub, hFt, fun G hGsub hGt ↦ ?_, hFcard⟩
  have hGsub' : G ⊆ weightShell (Fin n) (ZMod q) (Fintype.card (Fin n)) := by
    simpa [Fintype.card_fin] using hGsub
  have hbound := card_le_pow_sub_of_isWordTIntersecting_full (ι := Fin n) (α := ZMod q)
    (t := t) hGsub' hGt (by simpa [Fintype.card_fin, ZMod.card] using hcond)
  rw [hFcard]
  simpa [Fintype.card_fin, ZMod.card] using hbound

/-- Joint `[Nontrivial]` non-vacuity witness verifying simultaneous satisfiability of hypotheses and
exact conclusions across all introductory results on genuine `Fin n` and `ZMod q` objects:
1. Wilson rigidity on `Fin 7` (`t = 2, k = 3`) and threshold multiplicity on `Fin 6`
   (`t = 2, k = 3`);
2. Delsarte–Etzion code–anticode equality, `IsDiameterPerfectCWCode`, and `IsMaxSizeCWAnticode` on
   `Fin 3 → ZMod 3` (`n = 3, q = 3, k = 2, d = 3`);
3. Full-weight word `t`-intersection maximality and exact size `(q - 1) ^ (n - t)` on
   `Fin 4 → ZMod 4` (`t = 2, q = 4, n = 4`) and `Fin 17 → ZMod 17` (`t = 15, q = 17, n = 17`);
4. Exact unrestricted anticode cardinality `maxAnticodeCard (Fin 3) (ZMod 3) (3 - 2) = 3`. -/
theorem section_one_joint_nonvacuity_witness :
    let 𝒮₇ : Finset (Finset (Fin 7)) := Finset.trivialIntersectingStar {0, 1} 3
    let 𝒜₆ : Finset (Finset (Fin 6)) := Finset.akFirstFamily {0, 1, 2, 3} 2 3
    let C : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
    let A : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
    let F₄ : Finset (Fin 4 → ZMod 4) :=
      (weightShell (Fin 4) (ZMod 4) 4).filter fun x ↦
        ∀ i ∈ ({0, 1} : Finset (Fin 4)), x i = 1
    let T₁₅ : Finset (Fin 17) := Finset.univ.filter fun j : Fin 17 ↦ j.val < 15
    let F₁₇ : Finset (Fin 17 → ZMod 17) :=
      (weightShell (Fin 17) (ZMod 17) 17).filter fun x ↦ ∀ i ∈ T₁₅, x i = 1
    Nontrivial (Fin 7) ∧ Nontrivial (Fin 6) ∧ Nontrivial (Fin 3 → ZMod 3) ∧
      Nontrivial (Fin 4 → ZMod 4) ∧ Nontrivial (Fin 17 → ZMod 17) ∧
      ((𝒮₇ : Set (Finset (Fin 7))).Sized 3 ∧ (𝒮₇ : Set (Finset (Fin 7))).IsTIntersecting 2 ∧
        #𝒮₇ = (Fintype.card (Fin 7) - 2).choose (3 - 2)) ∧
      ((𝒜₆ : Set (Finset (Fin 6))).Sized 3 ∧ 𝒜₆.IsNontriviallyTIntersecting 2 ∧
        #𝒜₆ = (Fintype.card (Fin 6) - 2).choose (3 - 2)) ∧
      (IsCWCode C 3 2 ∧ IsCWAnticode A (3 - 1) 2 ∧
        IsDiameterPerfectCWCode C 3 2 ∧ IsMaxSizeCWAnticode A (3 - 1) 2 ∧
        IsAnticode A ((C : Set (Fin 3 → ZMod 3)).hammingMinDist - 1) ∧
        #C * #A = (3 : ℕ).choose 2 * (3 - 1) ^ 2) ∧
      (IsKTQIntersecting F₄ 2 4 ∧
        (∀ G : Finset (Fin 4 → ZMod 4),
          G ⊆ weightShell (Fin 4) (ZMod 4) 4 →
          IsWordTIntersecting G 2 → #G ≤ #F₄) ∧
        #F₄ = (4 - 1) ^ (4 - 2)) ∧
      (IsKTQIntersecting F₁₇ 15 17 ∧
        (∀ G : Finset (Fin 17 → ZMod 17),
          G ⊆ weightShell (Fin 17) (ZMod 17) 17 →
          IsWordTIntersecting G 15 → #G ≤ #F₁₇) ∧
        #F₁₇ = (17 - 1) ^ (17 - 15)) ∧
      maxAnticodeCard (Fin 3) (ZMod 3) (3 - 2) = 3 ^ (3 - 2) := by
  dsimp only
  have hS7_sz := Finset.sized_trivialIntersectingStar ({0, 1} : Finset (Fin 7)) 3
  have hS7_int :=
    (Finset.isTriviallyTIntersecting_trivialIntersectingStar
      (T := ({0, 1} : Finset (Fin 7))) (t := 2) (by decide) 3).isTIntersecting
  have hS7_card := Finset.card_trivialIntersectingStar
    (T := ({0, 1} : Finset (Fin 7))) (t := 2) (k := 3) (by decide) (by decide)
  have hA6_sz := Finset.sized_akFirstFamily ({0, 1, 2, 3} : Finset (Fin 6)) 2 3
  have hA6_nontriv := Finset.isNontriviallyTIntersecting_akFirstFamily
    (X := ({0, 1, 2, 3} : Finset (Fin 6))) (t := 2) (k := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hA6_card := (Finset.card_akFirstFamily_eq_choose_sub_iff
    (X := ({0, 1, 2, 3} : Finset (Fin 6))) (t := 2) (k := 3)
    (by decide) (by decide) (by decide)).mpr (by decide)
  have hnt4 : Nontrivial (Fin 4 → ZMod 4) :=
    ⟨⟨0, fun _ ↦ 1, fun h ↦ zmod_one_ne_zero (by decide) (congrFun h 0).symm⟩⟩
  have hnt17 : Nontrivial (Fin 17 → ZMod 17) :=
    ⟨⟨0, fun _ ↦ 1, fun h ↦ zmod_one_ne_zero (by decide) (congrFun h 0).symm⟩⟩
  let C : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
  let A : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
  have hC : IsCWCode C 3 2 := isCWCode_iff.mpr
    ⟨fun x hx ↦ by simp only [mem_weightShell, hammingNorm]; revert x hx; decide, by decide⟩
  have hA : IsCWAnticode A (3 - 1) 2 := isCWAnticode_iff.mpr
    ⟨fun x hx ↦ by simp only [mem_weightShell, hammingNorm]; revert x hx; decide,
      isAnticode_iff.mpr (by decide)⟩
  have hCne : C.Nonempty := ⟨![1, 1, 0], by simp [C]⟩
  have hprod : #C * #A = (3 : ℕ).choose 2 * (3 - 1) ^ 2 := by decide
  have hperf := ((delsarte_etzion_isCWCode_bound_and_equality hC hA).2 hCne).mp hprod
  have hC_min : (C : Set (Fin 3 → ZMod 3)).hammingMinDist = 3 := by
    have hCset_ne : (C : Set (Fin 3 → ZMod 3)).Nontrivial :=
      ⟨![1, 1, 0], by simp [C], ![0, 2, 1], by simp [C], by decide⟩
    refine le_antisymm ?_ ((Set.le_hammingMinDist_iff hCset_ne).mpr hC.dist_ge)
    have hle := Set.hammingMinDist_le (C := (C : Set (Fin 3 → ZMod 3)))
      (x := ![1, 1, 0]) (y := ![0, 2, 1]) (by simp [C]) (by simp [C]) (by decide)
    exact hle.trans (by decide)
  have hf4 := max_fixed_core_full_wordTIntersecting (n := 4) (q := 4) (t := 2)
    (by decide) (by decide) (Or.inr (Or.inr (Or.inr (by decide)))) ({0, 1} : Finset (Fin 4))
    (by decide)
  have hT15 : #(Finset.univ.filter fun j : Fin 17 ↦ j.val < 15) = 15 := by
    have hbij : #(Finset.univ.filter fun j : Fin 17 ↦ j.val < 15) = #(Finset.range 15) := by
      refine Finset.card_nbij (fun j ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj.2)
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hm⟩), rfl⟩
    rw [hbij, Finset.card_range]
  have hf17 := max_fixed_core_full_wordTIntersecting (n := 17) (q := 17) (t := 15)
    (by decide) (by decide) (Or.inr (Or.inr (Or.inr (by decide))))
    (Finset.univ.filter fun j : Fin 17 ↦ j.val < 15) hT15
  have hF4_max := thm_FFintersect_repaired (n := 4) (q := 4) (t := 2) (by decide) (by decide)
    (by decide) hf4.1 hf4.2.1 hf4.2.2.1
  have hF17_max := thm_bestFrankl_repaired (n := 17) (q := 17) (t := 15) (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr (by decide)))) hf17.1 hf17.2.1 hf17.2.2.1
  refine ⟨inferInstance, inferInstance, inferInstance, hnt4, hnt17,
    ⟨hS7_sz, hS7_int, hS7_card⟩,
    ⟨hA6_sz, hA6_nontriv, hA6_card⟩,
    ⟨hC, hA, hperf.1, hperf.2, ?_, hprod⟩,
    ⟨isKTQIntersecting_iff.mpr ⟨hf4.1, hf4.2.1⟩, hf4.2.2.1, hF4_max.mpr (by decide)⟩,
    ⟨isKTQIntersecting_iff.mpr ⟨hf17.1, hf17.2.1⟩, hf17.2.2.1, hF17_max⟩,
    max_anticode_unrestricted_sub (n := 3) (q := 3) (t := 2) (by decide) (by decide)⟩
  rw [hC_min]; exact hA.isAnticode

end Witnesses

end Papers.arxiv_2503_15116
