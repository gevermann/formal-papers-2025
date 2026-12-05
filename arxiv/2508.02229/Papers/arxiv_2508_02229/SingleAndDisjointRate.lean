module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Bariffi, Antonia Wachter-Zeh, Eitan
   Yaakobi, "Sequence Reconstruction over Coloring Channels for Protein Identification",
   arXiv:2508.02229 (v1), https://arxiv.org/abs/2508.02229v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02229.Defs

import Mathlib.Data.Sym.Card

/-!
# Information Rates and Capacities for Single and Disjoint Coloring Profiles

Formalization of Lemma 1 and Theorem 3 from Section III (`Sections/InfoRate_colorings.tex`) of
Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi,
*Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Main declarations

- `Papers.arxiv_2508_02229.singleProfile`: the length-`1` coloring profile consisting of a
  single coloring $I \subseteq \mathcal{A}_q$.
- `Papers.arxiv_2508_02229.card_outputSet_single`,
  `Papers.arxiv_2508_02229.mul_card_outputSet_single`,
  `Papers.arxiv_2508_02229.card_outputSet_single_eq_div`,
  `Papers.arxiv_2508_02229.infoRate_single`,
  `Papers.arxiv_2508_02229.tendsto_infoRate_single`,
  `Papers.arxiv_2508_02229.capacity_single`: Lemma 1,
  giving $|\mathcal{S}_q^{(n)}(I)| = \sum_{i=0}^n c^i = \frac{c^{n+1} - 1}{c - 1}$, the repaired
  finite-length rate $\mathcal{R}_n(q, c, I) = \frac{1}{n}\log_q(c^{n+1} - 1) -
  \frac{1}{n}\log_q(c - 1)$, and capacity $\mathcal{C}(q, c, I) = \log_q(c)$.
- `Papers.arxiv_2508_02229.lemma_one_sign_counterexample`: concrete counterexample at
  $(q, c, n) = (4, 3, 1)$ showing that the `+` sign in Lemma 1 (`Sections/InfoRate_colorings.tex`,
  line 13) evaluates to $2$ whereas the true rate is $1$.
- `Papers.arxiv_2508_02229.card_outputSet_disjoint_of_mul_eq`,
  `Papers.arxiv_2508_02229.card_outputSet_disjoint_of_mul_lt`,
  `Papers.arxiv_2508_02229.tendsto_infoRate_disjoint`,
  `Papers.arxiv_2508_02229.capacity_disjoint`: Theorem 3, giving
  $|\mathcal{S}_q^{(n)}(\mathbf{I})| = c^n \binom{n + t - 1}{t - 1}$ for $c t = q$,
  $|\mathcal{S}_q^{(n)}(\mathbf{I})| = \sum_{i=0}^n c^i \binom{i + t - 1}{t - 1}$ for $c t < q$,
  and $\mathcal{C}(q, c, \mathbf{I}) = \log_q(c)$ in both cases.

## Source correspondence

- `Sections/InfoRate_colorings.tex`:
  - Lemma 1 (, lines 6–19): `singleProfile`,
    `card_outputSet_single`, `mul_card_outputSet_single`, `card_outputSet_single_eq_div`,
    `infoRate_single`, `tendsto_infoRate_single`, `capacity_single`,
    `lemma_one_sign_counterexample`.
  - Theorem 3 (, lines 142–172): `card_outputSet_disjoint_of_mul_eq`,
    `card_outputSet_disjoint_of_mul_lt`, `tendsto_infoRate_disjoint`, `capacity_disjoint`.

## Formalization Notes

- In Lemma 1 (`Sections/InfoRate_colorings.tex`, line 13), the rate identity is printed with
  `+ \tfrac{1}{n}\log_q(c - 1)` instead of `- \tfrac{1}{n}\log_q(c - 1)` when expanding
  $\frac{1}{n}\log_q\bigl(\frac{c^{n+1}-1}{c-1}\bigr)$. `infoRate_single` formalizes the corrected
  formula with `-` and `lemma_one_sign_counterexample` witnesses the discrepancy at
  $(q, c, n) = (4, 3, 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2508_02229

section SingleColoringRate

/-- View a single coloring `I : Finset (Fin q)` as a coloring profile of size `1`. -/
def singleProfile {q : ℕ} (I : Finset (Fin q)) : Fin 1 → Finset (Fin q) :=
  fun _ ↦ I

/-- Definitional unfolding of `singleProfile`. -/
lemma singleProfile_def {q : ℕ} (I : Finset (Fin q)) :
    singleProfile I = fun _ ↦ I :=
  rfl

/-- Evaluation of `singleProfile` at its unique index. -/
@[simp, grind =]
lemma singleProfile_apply {q : ℕ} (I : Finset (Fin q)) (j : Fin 1) :
    singleProfile I j = I :=
  rfl

/-- Helper: every list `L : List (Fin q)` of length at most `n` whose symbols all lie in `I`
arises as `coloredSubseq I x` for some `x : Fin n → Fin q` whenever `I.card < q`. -/
private lemma exists_word_coloredSubseq_eq {q n : ℕ} {I : Finset (Fin q)} (hcq : I.card < q)
    {L : List (Fin q)} (hLmem : ∀ a ∈ L, a ∈ I) (hLlen : L.length ≤ n) :
    ∃ x : Fin n → Fin q, coloredSubseq I x = L := by
  have hex : ∃ a₀ : Fin q, a₀ ∉ I := by
    by_contra hnot
    push Not at hnot
    have huniv : Finset.univ ⊆ I := fun a _ ↦ hnot a
    have := Finset.card_le_card huniv
    simp at this
    omega
  obtain ⟨a₀, ha₀⟩ := hex
  let L' : List (Fin q) := L ++ List.replicate (n - L.length) a₀
  have hL'len : L'.length = n := by
    simp [L']
    omega
  let x : Fin n → Fin q := fun k ↦ L'.get (k.cast hL'len.symm)
  refine ⟨x, ?_⟩
  have hofFn : List.ofFn x = L' := by
    apply List.ext_getElem (by simp [hL'len])
    intro m hm1 hm2
    simp [x]
  rw [coloredSubseq_def, hofFn]
  simp only [L', List.filter_append]
  have h1 : L.filter (fun a ↦ decide (a ∈ I)) = L :=
    List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (hLmem a ha)
  have h2 : (List.replicate (n - L.length) a₀).filter (fun a ↦ decide (a ∈ I)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.mem_replicate.mp ha |>.2]
    simp [ha₀]
  rw [h1, h2, List.append_nil]

/-- For a `c`-coloring `I` over `Fin q` with `c < q`, the output set $\mathcal{S}_q^{(n)}(I)$
has cardinality $\sum_{i=0}^n c^i$. -/
theorem card_outputSet_single {q n c : ℕ} {I : Finset (Fin q)} (hI : I.card = c)
    (hcq : c < q) :
    (outputSet q n (singleProfile I)).card = ∑ i ∈ Finset.range (n + 1), c ^ i := by
  classical
  let Dom := Σ i : Fin (n + 1), (Fin i.1 → I)
  let φ : Dom → (Fin 1 → List (Fin q)) :=
    fun w _ ↦ List.ofFn (fun k : Fin w.1.1 ↦ (w.2 k).1)
  have himg : Finset.univ.image φ = outputSet q n (singleProfile I) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_outputSet_iff]
    constructor
    · rintro ⟨⟨i, w⟩, rfl⟩
      have hlen : (List.ofFn (fun k : Fin i.1 ↦ (w k).1)).length ≤ n := by
        simp
        omega
      obtain ⟨x, hx⟩ := exists_word_coloredSubseq_eq (hI.symm ▸ hcq)
        (fun a ha ↦ by
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
          exact (w k).2) hlen
      refine ⟨x, ?_⟩
      funext j
      fin_cases j
      simpa [φ] using hx
    · rintro ⟨x, rfl⟩
      have hlen : (coloredSubseq I x).length < n + 1 :=
        Nat.lt_succ_of_le (length_coloredSubseq_le I x)
      let i : Fin (n + 1) := ⟨(coloredSubseq I x).length, hlen⟩
      let w : Fin i.1 → I := fun k ↦ ⟨(coloredSubseq I x)[k.1]'k.2, by
        have hmem : (coloredSubseq I x)[k.1]'k.2 ∈ coloredSubseq I x := List.getElem_mem _
        exact (mem_coloredSubseq_iff.mp hmem).2⟩
      refine ⟨⟨i, w⟩, ?_⟩
      funext j
      fin_cases j
      simp only [φ, profileSubseq_apply, singleProfile_apply]
      apply List.ext_getElem (by simp [i])
      intro m hm1 hm2
      simp [w]
  have hinj : Function.Injective φ := by
    rintro ⟨⟨i₁, hi₁⟩, w₁⟩ ⟨⟨i₂, hi₂⟩, w₂⟩ heq
    have hlist : List.ofFn (fun k : Fin i₁ ↦ (w₁ k).1) = List.ofFn (fun k : Fin i₂ ↦ (w₂ k).1) :=
      congrFun heq 0
    have hlen : i₁ = i₂ := by
      have := congrArg List.length hlist
      simpa using this
    subst hlen
    have hw : w₁ = w₂ := by
      funext k
      apply Subtype.ext
      have := congrArg (fun L : List (Fin q) ↦ L[k.1]?) hlist
      simpa using this
    rw [hw]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  simp only [Dom, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe, hI, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]

/-- Geometric series identity for `card_outputSet_single`:
$(c - 1) |\mathcal{S}_q^{(n)}(I)| = c^{n+1} - 1$. -/
theorem mul_card_outputSet_single {q n c : ℕ} {I : Finset (Fin q)} (hI : I.card = c)
    (hcq : c < q) :
    (c - 1) * (outputSet q n (singleProfile I)).card = c ^ (n + 1) - 1 := by
  rw [card_outputSet_single hI hcq]
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have h1 : 1 ≤ c ^ (n + 1) := Nat.one_le_pow (n + 1) c hc
      have hle : c ^ (n + 1) ≤ c ^ (n + 2) := Nat.pow_le_pow_right hc (by omega)
      have h2 : (c - 1) * c ^ (n + 1) = c ^ (n + 2) - c ^ (n + 1) := by
        rw [Nat.sub_mul, one_mul, ← pow_succ']
      rw [Nat.add_assoc, show 1 + 1 = 2 from rfl]
      omega

/-- Exact rational/real closed form for the single-coloring output set cardinality when
`2 ≤ c < q`: $|\mathcal{S}_q^{(n)}(I)| = \frac{c^{n+1} - 1}{c - 1}$. -/
theorem card_outputSet_single_eq_div {q n c : ℕ} (hc : 2 ≤ c) (hcq : c < q)
    {I : Finset (Fin q)} (hI : I.card = c) :
    ((outputSet q n (singleProfile I)).card : ℝ) =
      ((c : ℝ) ^ (n + 1) - 1) / ((c : ℝ) - 1) := by
  have hmul_nat := mul_card_outputSet_single (n := n) hI hcq
  have hmul_real : ((c : ℝ) - 1) * ((outputSet q n (singleProfile I)).card : ℝ) =
      (c : ℝ) ^ (n + 1) - 1 := by
    have hcast : (((c - 1) * (outputSet q n (singleProfile I)).card : ℕ) : ℝ) =
        ((c ^ (n + 1) - 1 : ℕ) : ℝ) := congrArg Nat.cast hmul_nat
    have h1 : 1 ≤ c := by omega
    have h2 : 1 ≤ c ^ (n + 1) := Nat.one_le_pow (n + 1) c (by omega)
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
    exact hcast
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hcomm : ((outputSet q n (singleProfile I)).card : ℝ) * ((c : ℝ) - 1) =
      (c : ℝ) ^ (n + 1) - 1 := by
    linarith [mul_comm ((c : ℝ) - 1) ((outputSet q n (singleProfile I)).card : ℝ)]
  exact eq_div_of_mul_eq hc1.ne' hcomm

/-- For `2 ≤ q`, `2 ≤ c < q`, and `1 ≤ n`, the finite-length rate of a single `c`-coloring
channel equals $\frac{1}{n}\log_q(c^{n+1} - 1) - \frac{1}{n}\log_q(c - 1)$. -/
theorem infoRate_single {q n c : ℕ} (hq : 2 ≤ q) (hc : 2 ≤ c) (hcq : c < q) (_hn : 1 ≤ n)
    {I : Finset (Fin q)} (hI : I.card = c) :
    infoRate q n (singleProfile I) =
      Real.logb (q : ℝ) ((c : ℝ) ^ (n + 1) - 1) / (n : ℝ) -
        Real.logb (q : ℝ) ((c : ℝ) - 1) / (n : ℝ) := by
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hdiv := card_outputSet_single_eq_div (n := n) hc hcq hI
  have hcard_pos : (0 : ℝ) < ((outputSet q n (singleProfile I)).card : ℝ) :=
    Nat.cast_pos.mpr (card_outputSet_pos (by omega) n (singleProfile I))
  have hnum_pos : (0 : ℝ) < (c : ℝ) ^ (n + 1) - 1 := by
    have hmul_real : ((c : ℝ) - 1) * ((outputSet q n (singleProfile I)).card : ℝ) =
        (c : ℝ) ^ (n + 1) - 1 := by
      rw [hdiv]
      field_simp [hc1.ne']
    rw [← hmul_real]
    exact mul_pos hc1 hcard_pos
  rw [infoRate_def, hdiv, Real.logb_div hnum_pos.ne' hc1.ne', sub_div]

/-- Concrete witness at `q = 4`, `c = 3`, `n = 1`, and `I = {0, 1, 2}`: the true information rate
equals `1`, whereas the expression with `+` instead of `-` evaluates to `2`. -/
theorem lemma_one_sign_counterexample :
    let I : Finset (Fin 4) := {0, 1, 2}
    infoRate 4 1 (singleProfile I) = 1 ∧
      Real.logb (4 : ℝ) ((3 : ℝ) ^ (1 + 1) - 1) / (1 : ℝ) +
        Real.logb (4 : ℝ) ((3 : ℝ) - 1) / (1 : ℝ) = 2 := by
  intro I
  have hI : I.card = 3 := by decide
  have hrate := infoRate_single (q := 4) (n := 1) (c := 3) (by omega) (by omega) (by omega)
    (by omega) hI
  norm_num at hrate ⊢
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4ne : (4 : ℝ) ≠ 1 := by norm_num
  have h8 : Real.logb 4 8 = Real.logb 4 ((4 : ℝ) ^ (3 / 2 : ℝ)) := by
    congr 1
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : Real.logb 4 2 = Real.logb 4 ((4 : ℝ) ^ (1 / 2 : ℝ)) := by
    congr 1
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8, h2, Real.logb_rpow h4pos h4ne, Real.logb_rpow h4pos h4ne] at hrate ⊢
  constructor
  · linarith
  · norm_num

/-- Asymptotic information-rate limit for a single `c`-coloring channel with `2 ≤ q` and
`1 ≤ c < q`: $\lim_{n \to \infty} \mathcal{R}_n(q, c, I) = \log_q(c)$. -/
theorem tendsto_infoRate_single {q c : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) (hcq : c < q)
    {I : Finset (Fin q)} (hI : I.card = c) :
    Filter.Tendsto (fun n : ℕ ↦ infoRate q n (singleProfile I)) Filter.atTop
      (nhds (Real.logb (q : ℝ) (c : ℝ))) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp only [Nat.cast_one, Real.logb_one]
    have hcard : ∀ n : ℕ, (outputSet q n (singleProfile I)).card = n + 1 := fun n ↦ by
      rw [card_outputSet_single hI hcq]
      simp
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ Real.logb (q : ℝ) ((n : ℝ) + 1) / ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.logb (q : ℝ) x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := (q : ℝ)) 1 0 1 one_ne_zero
      exact hbase.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hmul := hlim0.mul hratio
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [infoRate_def, hcard n]
    push_cast
    rfl
  · have hlo : Filter.Tendsto (fun _ : ℕ ↦ Real.logb (q : ℝ) (c : ℝ)) Filter.atTop
        (nhds (Real.logb (q : ℝ) (c : ℝ))) := tendsto_const_nhds
    have hhi_aux : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) * Real.logb (q : ℝ) (c : ℝ))
        Filter.atTop (nhds (Real.logb (q : ℝ) (c : ℝ))) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      simpa using h1.mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi_aux ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hcpos : (0 : ℝ) < (c : ℝ) ^ n := by positivity
      have hle_nat : c ^ n ≤ (outputSet q n (singleProfile I)).card := by
        rw [card_outputSet_single hI hcq]
        exact Finset.single_le_sum (f := fun i ↦ c ^ i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self n))
      have hle_real : (c : ℝ) ^ n ≤ ((outputSet q n (singleProfile I)).card : ℝ) := by
        exact_mod_cast hle_nat
      have hlog := Real.logb_le_logb_of_le hq1 hcpos hle_real
      rw [Real.logb_pow] at hlog
      rw [infoRate_def, le_div_iff₀ hn0]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hmul := mul_card_outputSet_single (n := n) hI hcq
      have h1 : 1 ≤ c - 1 := by omega
      have hle_nat : (outputSet q n (singleProfile I)).card ≤ c ^ (n + 1) := by
        calc (outputSet q n (singleProfile I)).card
            ≤ (c - 1) * (outputSet q n (singleProfile I)).card := Nat.le_mul_of_pos_left _ h1
          _ = c ^ (n + 1) - 1 := hmul
          _ ≤ c ^ (n + 1) := Nat.sub_le _ _
      have hle_real : ((outputSet q n (singleProfile I)).card : ℝ) ≤ (c : ℝ) ^ (n + 1) := by
        exact_mod_cast hle_nat
      have hcard_pos : (0 : ℝ) < ((outputSet q n (singleProfile I)).card : ℝ) :=
        Nat.cast_pos.mpr (card_outputSet_pos (by omega) n (singleProfile I))
      have hlog := Real.logb_le_logb_of_le hq1 hcard_pos hle_real
      rw [Real.logb_pow, Nat.cast_add, Nat.cast_one] at hlog
      rw [infoRate_def, div_le_iff₀ hn0]
      have hmul_eq : (1 + 1 / (n : ℝ)) * Real.logb (q : ℝ) (c : ℝ) * (n : ℝ) =
          ((n : ℝ) + 1) * Real.logb (q : ℝ) (c : ℝ) := by
        field_simp [hn0.ne']
      linarith

/-- Capacity of a single `c`-coloring channel for `2 ≤ q` and `1 ≤ c < q`:
$\mathcal{C}(q, c, I) = \log_q(c)$. -/
theorem capacity_single {q c : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) (hcq : c < q)
    {I : Finset (Fin q)} (hI : I.card = c) :
    capacity q (singleProfile I) = Real.logb (q : ℝ) (c : ℝ) :=
  (tendsto_infoRate_single hq hc hcq hI).limsup_eq

end SingleColoringRate

section DisjointProfileRate

/-- Helper: filtering a list by `I j` when `I j ⊆ U` factors through filtering by `U`. -/
private lemma coloredSubseq_eq_filter_biUnion {q t n : ℕ} {I : Fin t → Finset (Fin q)}
    (x : Fin n → Fin q) (j : Fin t) :
    coloredSubseq (I j) x =
      (coloredSubseq (Finset.univ.biUnion I) x).filter (fun a ↦ decide (a ∈ I j)) := by
  classical
  rw [coloredSubseq_def, coloredSubseq_def, List.filter_filter]
  congr 1
  funext a
  by_cases ha : a ∈ I j
  · have haU : a ∈ Finset.univ.biUnion I := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩
    simp [ha, haU]
  · simp [ha]

/-- Helper: for a pairwise disjoint family `I : Fin t → Finset (Fin q)` with union `U`, the length
of any list `w` supported in `U` equals the sum of the lengths of its `I j`-filtered sublists. -/
private lemma sum_length_filter_disjoint {q t : ℕ} {I : Fin t → Finset (Fin q)}
    (hdisj : Pairwise (Function.onFun Disjoint I)) (w : List (Fin q))
    (hw : ∀ a ∈ w, a ∈ Finset.univ.biUnion I) :
    ∑ j : Fin t, (w.filter (fun a ↦ decide (a ∈ I j))).length = w.length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have haU : a ∈ Finset.univ.biUnion I := hw a List.mem_cons_self
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_biUnion.mp haU
    have hfirst : (∑ j : Fin t, if a ∈ I j then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hjne
        have hd : Disjoint (I j₀) (I j) := hdisj hjne.symm
        have hnot : a ∉ I j := Finset.disjoint_left.mp hd hj₀
        simp [hnot]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j₀))
    have hih : ∑ j : Fin t, (ws.filter (fun b ↦ decide (b ∈ I j))).length = ws.length :=
      ih (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
    have hstep : ∀ j : Fin t, ((a :: ws).filter (fun b ↦ decide (b ∈ I j))).length =
        (if a ∈ I j then 1 else 0) + (ws.filter (fun b ↦ decide (b ∈ I j))).length := by
      intro j
      by_cases haj : a ∈ I j <;> simp [haj, Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, hfirst, hih, List.length_cons]
    omega

/-- Helper: for a pairwise disjoint family `I : Fin t → Finset (Fin q)` with union `U`, the length
of `coloredSubseq U x` equals the sum of the lengths of `coloredSubseq (I j) x`. -/
private lemma length_coloredSubseq_biUnion {q t n : ℕ} {I : Fin t → Finset (Fin q)}
    (hdisj : Pairwise (Function.onFun Disjoint I)) (x : Fin n → Fin q) :
    (coloredSubseq (Finset.univ.biUnion I) x).length =
      ∑ j : Fin t, (coloredSubseq (I j) x).length := by
  have hsum := sum_length_filter_disjoint hdisj (coloredSubseq (Finset.univ.biUnion I) x)
    (fun a ha ↦ (mem_coloredSubseq_iff.mp ha).2)
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coloredSubseq_eq_filter_biUnion x j]

/-- Helper: the union `Finset.univ.biUnion I` of a disjoint `c`-coloring profile of size `t`
has cardinality `c * t`. -/
private lemma card_biUnion_disjoint {q t c : ℕ} {I : Fin t → Finset (Fin q)}
    (hI : IsDisjointColoringProfile c I) :
    (Finset.univ.biUnion I).card = c * t := by
  rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hI.2 hne)]
  simp [hI.1.2, Nat.mul_comm]

/-- Helper: a disjoint `c`-coloring profile of size `t` over `Fin q` satisfies `c * t ≤ q`. -/
private lemma mul_le_of_isDisjointColoringProfile {q t c : ℕ} {I : Fin t → Finset (Fin q)}
    (hI : IsDisjointColoringProfile c I) : c * t ≤ q := by
  rw [← card_biUnion_disjoint hI]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Helper: the sum of multiplicities `k.val.count j` over `j : Fin t` for `k : Sym (Fin t) i`
equals `i`. -/
private lemma sum_count_sym {t i : ℕ} (k : Sym (Fin t) i) :
    ∑ j : Fin t, k.val.count j = i := by
  have hsum : ∀ m : Multiset (Fin t), ∑ j : Fin t, m.count j = m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.count_cons, Finset.sum_add_distrib, ih]
      have h1 : (∑ j : Fin t, if a = j then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hjne
          simp [Ne.symm hjne]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a))
      rw [Multiset.card_cons]
      have h1' : (∑ j : Fin t, if j = a then 1 else 0) = 1 := by
        simp [eq_comm]
      rw [h1']
  exact (hsum k.val).trans k.prop

/-- Helper: the `Finset` of output tuples `y : Fin t → List (Fin q)` induced by words of exact
length `i` supported in `Finset.univ.biUnion I`. -/
private noncomputable def disjointSlice {q t : ℕ} (I : Fin t → Finset (Fin q)) (i : ℕ) :
    Finset (Fin t → List (Fin q)) :=
  Finset.univ.image fun p : Σ (k : Sym (Fin t) i), ∀ j : Fin t, Fin (k.val.count j) → I j ↦
    fun j ↦ List.ofFn (fun m : Fin (p.1.val.count j) ↦ (p.2 j m).1)

/-- Helper: `disjointSlice I i` has cardinality `c ^ i * (i + t - 1).choose (t - 1)`. -/
private lemma card_disjointSlice {q t c : ℕ} (ht : 1 ≤ t) {I : Fin t → Finset (Fin q)}
    (hI : IsDisjointColoringProfile c I) (i : ℕ) :
    (disjointSlice I i).card = c ^ i * (i + t - 1).choose (t - 1) := by
  classical
  let φ : (Σ (k : Sym (Fin t) i), ∀ j : Fin t, Fin (k.val.count j) → I j) →
      (Fin t → List (Fin q)) :=
    fun p j ↦ List.ofFn (fun m : Fin (p.1.val.count j) ↦ (p.2 j m).1)
  have hinj : Function.Injective φ := by
    rintro ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ heq
    have hk_count : ∀ j : Fin t, k₁.val.count j = k₂.val.count j := by
      intro j
      have := congrArg List.length (congrFun heq j)
      simpa [φ] using this
    have hk : k₁ = k₂ := Subtype.ext (Multiset.ext.mpr hk_count)
    subst hk
    have hf : f₁ = f₂ := by
      funext j m
      have hval : (f₁ j m).1 = (f₂ j m).1 := by
        have h := congrArg (fun L : List (Fin q) ↦ L[m.1]?) (congrFun heq j)
        simp only [φ, List.getElem?_ofFn, m.2, ↓reduceDIte, Option.some.injEq] at h
        exact h
      exact Subtype.ext hval
    rw [hf]
  rw [disjointSlice, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hprod : ∀ k : Sym (Fin t) i, ∏ j : Fin t, c ^ k.val.count j = c ^ i := by
    intro k
    calc ∏ j : Fin t, c ^ k.val.count j = c ^ ∑ j : Fin t, k.val.count j :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ k.val.count j) c
      _ = c ^ i := by rw [sum_count_sym]
  have hcard_dom : Fintype.card (Σ (k : Sym (Fin t) i), ∀ j : Fin t, Fin (k.val.count j) → I j) =
      (i + t - 1).choose (t - 1) * c ^ i := by
    rw [Fintype.card_sigma]
    have hterm : ∀ k : Sym (Fin t) i,
        Fintype.card (∀ j : Fin t, Fin (k.val.count j) → I j) = c ^ i := by
      intro k
      simp only [Fintype.card_pi, Fintype.card_coe, hI.1.2]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hprod k
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have hchoose : (t + i - 1).choose i = (i + t - 1).choose (t - 1) := by
      have heq_top : t + i - 1 = i + t - 1 := by omega
      rw [heq_top, ← Nat.choose_symm (by omega : i ≤ i + t - 1)]
      congr 1
      omega
    rw [hchoose]
  rw [hcard_dom, Nat.mul_comm]

/-- Helper: membership in `disjointSlice I i` characterizes tuples obtained by filtering a word
`w` of length `i` supported in `Finset.univ.biUnion I`. -/
private lemma mem_disjointSlice_iff {q t c : ℕ} {I : Fin t → Finset (Fin q)}
    (hI : IsDisjointColoringProfile c I) (i : ℕ) (y : Fin t → List (Fin q)) :
    y ∈ disjointSlice I i ↔
      ∃ w : List (Fin q), (∀ a ∈ w, a ∈ Finset.univ.biUnion I) ∧ w.length = i ∧
        ∀ j : Fin t, y j = w.filter (fun a ↦ decide (a ∈ I j)) := by
  classical
  simp only [disjointSlice, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, f⟩, rfl⟩
    let w : List (Fin q) :=
      (List.finRange t).flatMap (fun j ↦ List.ofFn (fun m : Fin (k.val.count j) ↦ (f j m).1))
    refine ⟨w, ?_, ?_, ?_⟩
    · intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨j, _, hmem⟩ := ha
      obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hmem
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (f j m).2⟩
    · simp only [w, List.length_flatMap, List.length_ofFn]
      exact sum_count_sym k
    · intro j₀
      simp only [w, List.filter_flatMap]
      have hpart : ∀ j ∈ List.finRange t,
          (List.ofFn (fun m : Fin (k.val.count j) ↦ (f j m).1)).filter
            (fun a ↦ decide (a ∈ I j₀)) =
          if j = j₀ then List.ofFn (fun m : Fin (k.val.count j₀) ↦ (f j₀ m).1) else [] := by
        intro j _
        split_ifs with hjj
        · subst hjj
          exact List.filter_eq_self.mpr fun a ha ↦ by
            obtain ⟨m, rfl⟩ := List.mem_ofFn.mp ha
            exact decide_eq_true (f j m).2
        · rw [List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨m, rfl⟩ := List.mem_ofFn.mp ha
          have hd : Disjoint (I j) (I j₀) := hI.2 hjj
          have hnot : (f j m).1 ∉ I j₀ := Finset.disjoint_left.mp hd (f j m).2
          simp [hnot]
      rw [List.flatMap_congr hpart]
      have hfm : ∀ L : List (Fin t), L.Nodup →
          L.flatMap (fun j ↦ if j = j₀ then
            List.ofFn (fun m : Fin (k.val.count j₀) ↦ (f j₀ m).1) else []) =
          if j₀ ∈ L then List.ofFn (fun m : Fin (k.val.count j₀) ↦ (f j₀ m).1) else [] := by
        intro L hnd
        induction L with
        | nil => simp
        | cons a ls ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons, List.mem_cons]
          by_cases ha : a = j₀
          · subst ha
            have hnotmem : a ∉ ls := hnd.1
            have hls : ls.flatMap (fun j ↦ if j = a then
                List.ofFn (fun m : Fin (k.val.count a) ↦ (f a m).1) else []) = [] := by
              rw [ih hnd.2, ite_eq_right (fun h ↦ False.elim (hnotmem h))]
            simp only [↓reduceIte, hls, List.append_nil, true_or]
          · have hne : j₀ ≠ a := Ne.symm ha
            simp only [ha, ↓reduceIte, hne, false_or, List.nil_append]
            exact ih hnd.2
      rw [hfm (List.finRange t) (List.nodup_finRange t)]
      simp [List.mem_finRange]
  · rintro ⟨w, hwU, hwlen, hy⟩
    let counts : Multiset (Fin t) := ∑ j : Fin t, Multiset.replicate (y j).length j
    have hcard : counts.card = i := by
      have h1 : counts.card = ∑ j : Fin t, (y j).length := by
        simp [counts]
      have h2 : ∑ j : Fin t, (y j).length = w.length := by
        simp_rw [hy]
        exact sum_length_filter_disjoint hI.2 w hwU
      omega
    let k : Sym (Fin t) i := ⟨counts, hcard⟩
    have hcount_j : ∀ j : Fin t, k.val.count j = (y j).length := by
      intro j
      simp only [k, counts, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hjne
        rw [ite_eq_right (fun h ↦ False.elim (hjne h))]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j))
    let f : ∀ j : Fin t, Fin (k.val.count j) → I j := fun j m ↦
      ⟨(y j)[m.1]'(by have := hcount_j j; omega), by
        let a := (y j)[m.1]'(by have := hcount_j j; omega)
        have hmem : a ∈ y j := List.getElem_mem _
        rw [hy j] at hmem
        exact decide_eq_true_iff.mp (List.mem_filter.mp hmem).2⟩
    refine ⟨⟨k, f⟩, ?_⟩
    funext j
    apply List.ext_getElem (by simp only [Sym.val_eq_coe, List.length_ofFn]; exact hcount_j j)
    intro m hm1 hm2
    simp [f]

/-- Helper: `disjointSlice I i₁` and `disjointSlice I i₂` are disjoint whenever `i₁ ≠ i₂`. -/
private lemma disjoint_disjointSlice {q t c : ℕ} {I : Fin t → Finset (Fin q)}
    (hI : IsDisjointColoringProfile c I) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (disjointSlice I i₁) (disjointSlice I i₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨w₁, hw₁U, hw₁len, hy₁'⟩ := (mem_disjointSlice_iff hI i₁ y).mp hy₁
  obtain ⟨w₂, hw₂U, hw₂len, hy₂'⟩ := (mem_disjointSlice_iff hI i₂ y).mp hy₂
  have h1 : ∑ j : Fin t, (y j).length = i₁ := by
    simp_rw [hy₁']
    exact (sum_length_filter_disjoint hI.2 w₁ hw₁U).trans hw₁len
  have h2 : ∑ j : Fin t, (y j).length = i₂ := by
    simp_rw [hy₂']
    exact (sum_length_filter_disjoint hI.2 w₂ hw₂U).trans hw₂len
  omega

/-- For a disjoint $c$-coloring profile $\mathbf{I}$ of size $t$ (`1 ≤ t`) over $\mathcal{A}_q$
with $ct = q$, $|\mathcal{S}_q^{(n)}(\mathbf{I})| = c^n \binom{n + t - 1}{t - 1}$. -/
theorem card_outputSet_disjoint_of_mul_eq {q t c : ℕ} (ht : 1 ≤ t)
    {I : Fin t → Finset (Fin q)} (hI : IsDisjointColoringProfile c I) (hmul : c * t = q)
    (n : ℕ) :
    (outputSet q n I).card = c ^ n * (n + t - 1).choose (t - 1) := by
  have hU_univ : Finset.univ.biUnion I = (Finset.univ : Finset (Fin q)) := by
    apply Finset.eq_univ_of_card
    rw [card_biUnion_disjoint hI, hmul, Fintype.card_fin]
  have heq : outputSet q n I = disjointSlice I n := by
    ext y
    rw [mem_outputSet_iff, mem_disjointSlice_iff hI n y]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨List.ofFn x, ?_, by simp, fun j ↦ rfl⟩
      intro a _
      rw [hU_univ]
      exact Finset.mem_univ a
    · rintro ⟨w, _, hwlen, hy⟩
      let x : Fin n → Fin q := fun k ↦ w.get (k.cast hwlen.symm)
      refine ⟨x, ?_⟩
      have hofFn : List.ofFn x = w := by
        apply List.ext_getElem (by simp [hwlen])
        intro m hm1 hm2
        simp [x]
      funext j
      rw [hy j, profileSubseq_apply, coloredSubseq_def, hofFn]
  rw [heq, card_disjointSlice ht hI n]

/-- For a disjoint $c$-coloring profile $\mathbf{I}$ of size $t$ (`1 ≤ t`) over $\mathcal{A}_q$
with $ct < q$,
$|\mathcal{S}_q^{(n)}(\mathbf{I})| = \sum_{i=0}^n c^i \binom{i + t - 1}{t - 1}$. -/
theorem card_outputSet_disjoint_of_mul_lt {q t c : ℕ} (ht : 1 ≤ t)
    {I : Fin t → Finset (Fin q)} (hI : IsDisjointColoringProfile c I) (hmul : c * t < q)
    (n : ℕ) :
    (outputSet q n I).card =
      ∑ i ∈ Finset.range (n + 1), c ^ i * (i + t - 1).choose (t - 1) := by
  classical
  have hU_lt : (Finset.univ.biUnion I).card < q := by
    rw [card_biUnion_disjoint hI]
    exact hmul
  have heq : outputSet q n I = (Finset.range (n + 1)).biUnion (disjointSlice I) := by
    ext y
    rw [mem_outputSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, rfl⟩
      let w := coloredSubseq (Finset.univ.biUnion I) x
      have hwlen : w.length < n + 1 :=
        Nat.lt_succ_of_le (length_coloredSubseq_le _ x)
      refine ⟨w.length, Finset.mem_range.mpr hwlen, ?_⟩
      rw [mem_disjointSlice_iff hI]
      refine ⟨w, fun a ha ↦ (mem_coloredSubseq_iff.mp ha).2, rfl, fun j ↦ ?_⟩
      exact coloredSubseq_eq_filter_biUnion x j
    · rintro ⟨i, hi, hy⟩
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      obtain ⟨w, hwU, hwlen, hyw⟩ := (mem_disjointSlice_iff hI i y).mp hy
      obtain ⟨x, hx⟩ := exists_word_coloredSubseq_eq hU_lt hwU (hwlen ▸ hin)
      refine ⟨x, ?_⟩
      funext j
      rw [hyw j, profileSubseq_apply, coloredSubseq_eq_filter_biUnion x j, hx]
  rw [heq, Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ disjoint_disjointSlice hI hne)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact card_disjointSlice ht hI i

/-- For `2 ≤ q`, `1 ≤ t`, `1 ≤ c`, and any disjoint `c`-coloring profile $\mathbf{I}$ of size
$t$, $\lim_{n \to \infty} \mathcal{R}_n(q, c, \mathbf{I}) = \log_q(c)$. -/
theorem tendsto_infoRate_disjoint {q t c : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (hc : 1 ≤ c)
    {I : Fin t → Finset (Fin q)} (hI : IsDisjointColoringProfile c I) :
    Filter.Tendsto (fun n : ℕ ↦ infoRate q n I) Filter.atTop
      (nhds (Real.logb (q : ℝ) (c : ℝ))) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hmul_le : c * t ≤ q := mul_le_of_isDisjointColoringProfile hI
  have hcard_bounds : ∀ n : ℕ,
      c ^ n ≤ (outputSet q n I).card ∧
        (outputSet q n I).card ≤ (n + 1) * c ^ n * (n + t - 1).choose (t - 1) := by
    intro n
    have hchoose_pos : 1 ≤ (n + t - 1).choose (t - 1) :=
      Nat.choose_pos (by omega)
    rcases eq_or_lt_of_le hmul_le with hmul | hmul
    · rw [card_outputSet_disjoint_of_mul_eq ht hI hmul n]
      refine ⟨?_, ?_⟩
      · calc c ^ n = c ^ n * 1 := (Nat.mul_one _).symm
          _ ≤ c ^ n * (n + t - 1).choose (t - 1) := Nat.mul_le_mul_left _ hchoose_pos
      · calc c ^ n * (n + t - 1).choose (t - 1)
            = 1 * (c ^ n * (n + t - 1).choose (t - 1)) := (Nat.one_mul _).symm
          _ ≤ (n + 1) * (c ^ n * (n + t - 1).choose (t - 1)) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) * c ^ n * (n + t - 1).choose (t - 1) := by ring
    · rw [card_outputSet_disjoint_of_mul_lt ht hI hmul n]
      refine ⟨?_, ?_⟩
      · calc c ^ n = c ^ n * 1 := (Nat.mul_one _).symm
          _ ≤ c ^ n * (n + t - 1).choose (t - 1) := Nat.mul_le_mul_left _ hchoose_pos
          _ ≤ ∑ i ∈ Finset.range (n + 1), c ^ i * (i + t - 1).choose (t - 1) :=
              Finset.single_le_sum (f := fun i ↦ c ^ i * (i + t - 1).choose (t - 1))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      · have hterm : ∀ i ∈ Finset.range (n + 1),
            c ^ i * (i + t - 1).choose (t - 1) ≤
              c ^ n * (n + t - 1).choose (t - 1) := by
          intro i hi
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hc hin)
            (Nat.choose_le_choose (t - 1) (by omega))
        calc ∑ i ∈ Finset.range (n + 1), c ^ i * (i + t - 1).choose (t - 1)
            ≤ ∑ _ ∈ Finset.range (n + 1), c ^ n * (n + t - 1).choose (t - 1) :=
              Finset.sum_le_sum hterm
          _ = (n + 1) * (c ^ n * (n + t - 1).choose (t - 1)) := by
              simp [smul_eq_mul]
          _ = (n + 1) * c ^ n * (n + t - 1).choose (t - 1) := by ring
  have hlo : Filter.Tendsto (fun _ : ℕ ↦ Real.logb (q : ℝ) (c : ℝ)) Filter.atTop
      (nhds (Real.logb (q : ℝ) (c : ℝ))) := tendsto_const_nhds
  have hlog_div0 : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (q : ℝ) ((n : ℝ) + (t : ℝ)) / ((n : ℝ) + (t : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.logb (q : ℝ) x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := (q : ℝ)) 1 0 1 one_ne_zero
    exact hbase.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (t : ℝ) tendsto_natCast_atTop_atTop)
  have hratio_t : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + (t : ℝ)) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + (t : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlog_div : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (q : ℝ) ((n : ℝ) + (t : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hmul := hlog_div0.mul hratio_t
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hpos : (n : ℝ) + (t : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  have hhi : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (q : ℝ) (c : ℝ) +
        (t : ℝ) * (Real.logb (q : ℝ) ((n : ℝ) + (t : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds (Real.logb (q : ℝ) (c : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlog_div)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hcpos : (0 : ℝ) < (c : ℝ) ^ n := by positivity
    have hle_real : (c : ℝ) ^ n ≤ ((outputSet q n I).card : ℝ) := by
      exact_mod_cast (hcard_bounds n).1
    have hlog := Real.logb_le_logb_of_le hq1 hcpos hle_real
    rw [Real.logb_pow] at hlog
    rw [infoRate_def, le_div_iff₀ hn0]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hcard_pos : (0 : ℝ) < ((outputSet q n I).card : ℝ) :=
      Nat.cast_pos.mpr (card_outputSet_pos (by omega) n I)
    have hchoose_le : (n + t - 1).choose (t - 1) ≤ (n + t) ^ (t - 1) :=
      (Nat.choose_le_pow (n + t - 1) (t - 1)).trans (Nat.pow_le_pow_left (by omega) _)
    have hpoly : (n + 1) * (n + t - 1).choose (t - 1) ≤ (n + t) ^ t := by
      calc (n + 1) * (n + t - 1).choose (t - 1)
          ≤ (n + t) * (n + t) ^ (t - 1) := Nat.mul_le_mul (by omega) hchoose_le
        _ = (n + t) ^ (t - 1 + 1) := (pow_succ' _ _).symm
        _ = (n + t) ^ t := by congr 1; omega
    have hle_nat : (outputSet q n I).card ≤ c ^ n * (n + t) ^ t := by
      calc (outputSet q n I).card
          ≤ (n + 1) * c ^ n * (n + t - 1).choose (t - 1) := (hcard_bounds n).2
        _ = c ^ n * ((n + 1) * (n + t - 1).choose (t - 1)) := by ring
        _ ≤ c ^ n * (n + t) ^ t := Nat.mul_le_mul_left _ hpoly
    have hle_real : ((outputSet q n I).card : ℝ) ≤
        (c : ℝ) ^ n * ((n : ℝ) + (t : ℝ)) ^ t := by
      exact_mod_cast hle_nat
    have hlog := Real.logb_le_logb_of_le hq1 hcard_pos hle_real
    have hcn_ne : (c : ℝ) ^ n ≠ 0 := by positivity
    have hnt_ne : ((n : ℝ) + (t : ℝ)) ^ t ≠ 0 := by positivity
    rw [Real.logb_mul hcn_ne hnt_ne, Real.logb_pow, Real.logb_pow] at hlog
    rw [infoRate_def, div_le_iff₀ hn0]
    have hmul_eq : (Real.logb (q : ℝ) (c : ℝ) +
        (t : ℝ) * (Real.logb (q : ℝ) ((n : ℝ) + (t : ℝ)) / (n : ℝ))) * (n : ℝ) =
        (n : ℝ) * Real.logb (q : ℝ) (c : ℝ) +
          (t : ℝ) * Real.logb (q : ℝ) ((n : ℝ) + (t : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
      field_simp [hn_ne]
    linarith

/-- For `2 ≤ q`, `1 ≤ t`, `1 ≤ c`, and any disjoint `c`-coloring profile $\mathbf{I}$ of size
$t$, $\mathcal{C}(q, c, \mathbf{I}) = \log_q(c)$. -/
theorem capacity_disjoint {q t c : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (hc : 1 ≤ c)
    {I : Fin t → Finset (Fin q)} (hI : IsDisjointColoringProfile c I) :
    capacity q I = Real.logb (q : ℝ) (c : ℝ) :=
  (tendsto_infoRate_disjoint hq ht hc hI).limsup_eq

/-- Concrete non-vacuity sanity check for `IsDisjointColoringProfile 2` in both the full-alphabet
case `c * t = q` (`q = 4, t = 2`) and the strict sub-alphabet case `c * t < q` (`q = 5, t = 2`). -/
private theorem disjoint_profile_nonvacuity_check :
    let I₄ : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
    let I₅ : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3}]
    IsDisjointColoringProfile 2 I₄ ∧
      (outputSet 4 2 I₄).card = 12 ∧
      IsDisjointColoringProfile 2 I₅ ∧
      (outputSet 5 2 I₅).card = 17 := by
  intro I₄ I₅
  have hI₄ : IsDisjointColoringProfile 2 I₄ :=
    isDisjointColoringProfile_of_pairwiseDisjoint (by omega) (fun j ↦ by fin_cases j <;> decide)
      (fun i j hne ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
  have hI₅ : IsDisjointColoringProfile 2 I₅ :=
    isDisjointColoringProfile_of_pairwiseDisjoint (by omega) (fun j ↦ by fin_cases j <;> decide)
      (fun i j hne ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
  refine ⟨hI₄, ?_, hI₅, ?_⟩
  · have h4 := card_outputSet_disjoint_of_mul_eq (q := 4) (t := 2) (c := 2)
      (by omega) hI₄ (by omega) 2
    simpa using h4
  · have h5 := card_outputSet_disjoint_of_mul_lt (q := 5) (t := 2) (c := 2)
      (by omega) hI₅ (by omega) 2
    simpa [Finset.sum_range_succ] using h5

end DisjointProfileRate

end Papers.arxiv_2508_02229
