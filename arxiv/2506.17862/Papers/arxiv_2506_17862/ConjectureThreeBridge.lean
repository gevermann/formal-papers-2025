module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Doron Zeilberger,
   "Proofs Of Three Geode Conjectures", arXiv:2506.17862 (v1), https://arxiv.org/abs/2506.17862v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17862.ConjectureThreeCaseOne
public import Papers.arxiv_2506_17862.ConjectureThreePartitions

/-!
# The Third Geode Conjecture: $a > 1$ Polynomial-Division Bridge (Section 3)

This module formalizes the $a > 1$ polynomial-division bridge of Section 3 (`geode.tex:313–342` in
`arXiv:2506.17862` v1), connecting the $2a$-variate Lagrange inversion expansion to the
partition identity `\eqref{conj3claim}`:
- **Alternating bivariate specialization** (`polyTwoAAlt`, `polyTwoAAlt_def`): substitutes
  $t_1 = -f, t_2 = f, \dots, t_{2a-1} = -f$ while leaving $t_{2a} = t$ free, using
  $(-1)^{m_1 + m_3 + \cdots + m_{2a-1}} = (-1)^{|\lambda|}$.
- **Root vanishing and explicit linear division** (`polyTwoAAlt_self_eq_zero`,
  `polyTwoAAlt_eq_sub_mul_geode`, `polyTwoAAlt_eq_sub_mul_double_sum`): proves $P_{2a, n}(f, f) = 0$
  and factors $P_{2a, n}(f, t) = (t - f) Q_{2a, n}(f, t)$ via the Wildberger–Rubine series
  factorization $\mathbf{S} = 1 + (t_1 + \cdots + t_{2a})\mathbf{G}$ (`geode.tex:320–328`).
- **Bridge to `\eqref{conj3claim}` and power evaluation** (`geode_twoA_alt_sum_eq_conj3_claim_lhs`,
  `geode_twoA_alt_sum_eq_pow`, `geode_twoA_alt_sum_one_eq_conj3_a_eq_one`): sets $f = t = 1$ in the
  quotient, swaps the double sum (`n - m_{2a}` terms), applies `hyperCatalan_twoA_eq_rat` to
  match the left-hand side of `conj3_claim`, deduces $\sum (-1)^{|\lambda|} G[m] = a^{n-1}$, and
  verifies agreement with `conj3_a_eq_one_geode_sum` at $a = 1$.

## Main declarations

- `Papers.arxiv_2506_17862.polyTwoAAlt`, `Papers.arxiv_2506_17862.polyTwoAAlt_def`: degree-`n`
  alternating Hyper-Catalan polynomial $P_{2a, n}(f, t)$ (`geode.tex:315–318`).
- `Papers.arxiv_2506_17862.polyTwoAAlt_self_eq_zero`: vanishing $P_{2a, n}(f, f) = 0$ for
  `1 ≤ n`.
- `Papers.arxiv_2506_17862.polyTwoAAlt_eq_sub_mul_geode`,
  `Papers.arxiv_2506_17862.polyTwoAAlt_eq_sub_mul_double_sum`: explicit division of
  $P_{2a, n}(f, t)$ by $t - f$ (`geode.tex:320–328`).
- `Papers.arxiv_2506_17862.geode_twoA_alt_sum_eq_conj3_claim_lhs`,
  `Papers.arxiv_2506_17862.geode_twoA_alt_sum_eq_pow`: identification of the alternating Geode
  sum with the left-hand side of `conj3_claim` and evaluation to $a^{n-1}$ (`geode.tex:329–342`).
- `Papers.arxiv_2506_17862.geode_twoA_alt_sum_one_eq_conj3_a_eq_one`: verification that at
  `a = 1` the alternating $2a$-variate Geode sum coincides with `conj3_a_eq_one_geode_sum`.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862` v1, `\end{document}` at line 466):
  - Section 3 $a > 1$ specialization (`geode.tex:313–318`): `polyTwoAAlt`, `polyTwoAAlt_def`.
  - Division by $t_{2a} - f$ (`geode.tex:320–328`): `polyTwoAAlt_self_eq_zero`,
    `polyTwoAAlt_eq_sub_mul_geode`, `polyTwoAAlt_eq_sub_mul_double_sum`.
  - Reduction to `\eqref{conj3claim}` (`geode.tex:329–342`):
    `geode_twoA_alt_sum_eq_conj3_claim_lhs`, `geode_twoA_alt_sum_eq_pow`,
    `geode_twoA_alt_sum_one_eq_conj3_a_eq_one`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-! ### Alternating $2a$-variate polynomial $P_{2a, n}(f, t)$ (`geode.tex:313–318`) -/

/-- The degree-`n` alternating Hyper-Catalan polynomial obtained by setting
$t_1 = -f, t_2 = f, \dots, t_{2a-1} = -f$ and leaving $t_{2a} = t$ free (`geode.tex:315–318`),
using $(-1)^{m_1 + m_3 + \cdots + m_{2a-1}} = (-1)^{|\lambda|}$:
$$P_{2a, n}(f, t) = \sum_{\substack{m_1 + \cdots + m_{2a} = n}}
  (-1)^{|\lambda|} C[m_1, \dots, m_{2a}]\, f^{n - m_{2a}} t^{m_{2a}}.$$ -/
@[expose] noncomputable def polyTwoAAlt (a n : ℕ) (ha : 1 ≤ a) (f t : ℚ) : ℚ :=
  ∑ m ∈ partFinset a n,
    (-1 : ℚ) ^ partSize m *
      (Nat.hyperCatalan (twoAArity a) (∑ i : Fin (2 * a), Finsupp.single i (m i)) : ℚ) *
      f ^ (n - m ⟨2 * a - 1, by omega⟩) * t ^ (m ⟨2 * a - 1, by omega⟩)

/-- Unfolding formula for `polyTwoAAlt`. -/
theorem polyTwoAAlt_def (a n : ℕ) (ha : 1 ≤ a) (f t : ℚ) :
    polyTwoAAlt a n ha f t =
      ∑ m ∈ partFinset a n,
        (-1 : ℚ) ^ partSize m *
          (Nat.hyperCatalan (twoAArity a) (∑ i : Fin (2 * a), Finsupp.single i (m i)) : ℚ) *
          f ^ (n - m ⟨2 * a - 1, by omega⟩) * t ^ (m ⟨2 * a - 1, by omega⟩) := rfl

/-! ### Multi-index helpers and sliced generating-function recurrence -/

private noncomputable def tupleFinsupp {a : ℕ} (m : Fin (2 * a) → ℕ) : Fin (2 * a) →₀ ℕ :=
  ∑ j : Fin (2 * a), Finsupp.single j (m j)

private lemma tupleFinsupp_apply {a : ℕ} (m : Fin (2 * a) → ℕ) (j : Fin (2 * a)) :
    tupleFinsupp m j = m j := by
  classical
  simp [tupleFinsupp, Finset.sum_apply', Finsupp.single_apply]

private lemma tupleFinsupp_sub_single_eq {a : ℕ} (m : Fin (2 * a) → ℕ) (j : Fin (2 * a)) :
    tupleFinsupp m - Finsupp.single j 1 = tupleFinsupp (Function.update m j (m j - 1)) := by
  classical
  ext i
  rw [Finsupp.coe_tsub, Pi.sub_apply, tupleFinsupp_apply, tupleFinsupp_apply,
    Finsupp.single_apply, Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma prod_alternSign_tupleFinsupp (a : ℕ) (m : Fin (2 * a) → ℕ) :
    (tupleFinsupp m).prod (fun j k ↦ (alternSign a j : ℚ) ^ k) = (-1 : ℚ) ^ partSize m := by
  classical
  rw [Finsupp.prod_of_support_subset (tupleFinsupp m)
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hcongr :
      ∏ j : Fin (2 * a), (alternSign a j : ℚ) ^ tupleFinsupp m j =
        ∏ j : Fin (2 * a), (-1 : ℚ) ^ (((j : ℕ) + 1) * m j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [tupleFinsupp_apply, alternSign_cast, ← pow_mul]
  rw [hcongr, Finset.prod_pow_eq_pow_sum, partSize_def]

private lemma rescale_X_eq {σ R : Type*} [CommRing R] (v : σ → R) (j : σ) :
    MvPowerSeries.rescale v (MvPowerSeries.X j) = MvPowerSeries.C (v j) * MvPowerSeries.X j := by
  classical
  ext d
  rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with hd
  · subst hd
    rw [Finsupp.prod_single_index (h := fun s m ↦ v s ^ m) (pow_zero _), pow_one]
  · rw [mul_zero, mul_zero]

private lemma coeff_sum_C_mul_X_mul {σ R : Type*} [Fintype σ] [CommRing R]
    (v : σ → R) (F : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d
        ((∑ j : σ, MvPowerSeries.C (v j) * MvPowerSeries.X j) * F) =
      ∑ j : σ, v j * (if d j = 0 then 0 else MvPowerSeries.coeff (d - Finsupp.single j 1) F) := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_mul_eq]

private lemma sum_alternSign_erase_last (a : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ (Finset.univ : Finset (Fin (2 * a))).erase ⟨2 * a - 1, by omega⟩,
        (alternSign a j : ℚ) = -1 := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * a)))
    (fun j ↦ (alternSign a j : ℚ)) (Finset.mem_univ lastIdx)
  rw [sum_alternSign_eq_zero (R := ℚ) a] at hadd
  have hlast : (alternSign a lastIdx : ℚ) = 1 := by
    rw [alternSign_cast]
    have hexp : ((lastIdx : ℕ) + 1) = 2 * a := by dsimp [lastIdx]; omega
    rw [hexp, pow_mul]
    norm_num
  linarith

private noncomputable def hcSlice (a n k : ℕ) (ha : 1 ≤ a) : ℚ :=
  ∑ m ∈ partFinset a n,
    if m ⟨2 * a - 1, by omega⟩ = k then
      (-1 : ℚ) ^ partSize m *
        (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
    else 0

private noncomputable def geodeSlice (a n k : ℕ) (ha : 1 ≤ a) : ℚ :=
  ∑ m ∈ partFinset a n,
    if m ⟨2 * a - 1, by omega⟩ = k then
      (-1 : ℚ) ^ partSize m *
        (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ)
    else 0

private lemma sum_update_add_eq {α : Type*} [Fintype α] [DecidableEq α]
    (m : α → ℕ) (j : α) (b : ℕ) :
    Finset.univ.sum (Function.update m j b) + m j = Finset.univ.sum m + b := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset α) (Function.update m j b)
    (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset α) m (Finset.mem_univ j)
  have herase :
      ∑ i ∈ (Finset.univ : Finset α).erase j, Function.update m j b i =
        ∑ i ∈ (Finset.univ : Finset α).erase j, m i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [Function.update_self, herase] at h1
  change b + _ = Finset.univ.sum (Function.update m j b) at h1
  change m j + _ = Finset.univ.sum m at h2
  omega

private lemma sum_geodeSlice_update_erase (a n k : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (j : Fin (2 * a)) (hj : j ≠ ⟨2 * a - 1, by omega⟩) :
    (∑ m ∈ partFinset a n,
        if m ⟨2 * a - 1, by omega⟩ = k ∧ m j ≠ 0 then
          (-1 : ℚ) ^ partSize (Function.update m j (m j - 1)) *
            (Nat.geode (twoAArity a) (tupleFinsupp (Function.update m j (m j - 1))) : ℚ)
        else 0) =
      if k = n then 0 else geodeSlice a (n - 1) k ha := by
  classical
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  split_ifs with hkn
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsum : ∑ i : Fin (2 * a), m i = n := (Finset.mem_piAntidiag.mp hm).1
    split_ifs with hcond
    · exfalso
      have hlast : m lastIdx = k := hcond.1
      have hmj : m j ≠ 0 := hcond.2
      have hle : m j + m lastIdx ≤ ∑ i : Fin (2 * a), m i := by
        rw [← Finset.sum_pair hj]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    · rfl
  · rw [← Finset.sum_filter, geodeSlice, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ Function.update m j (m j - 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag] at hm ⊢
      obtain ⟨⟨hsum, _⟩, hlast, hmj⟩ := hm
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · have hupd := sum_update_add_eq m j (m j - 1)
        omega
      · rw [Function.update_of_ne hj.symm]
        exact hlast
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter] at hm₁ hm₂
      have hm1j : m₁ j ≠ 0 := hm₁.2.2
      have hm2j : m₂ j ≠ 0 := hm₂.2.2
      ext i
      by_cases hij : i = j
      · subst hij
        have h1 : ∑ r : Fin (2 * a), m₁ r = n := (Finset.mem_piAntidiag.mp hm₁.1).1
        have h2 : ∑ r : Fin (2 * a), m₂ r = n := (Finset.mem_piAntidiag.mp hm₂.1).1
        have herase :
            ∑ r ∈ (Finset.univ : Finset (Fin (2 * a))).erase i, m₁ r =
              ∑ r ∈ (Finset.univ : Finset (Fin (2 * a))).erase i, m₂ r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hfr := congrFun heq r
          simpa [Function.update_of_ne hri] using hfr
        have ha1 := Finset.add_sum_erase Finset.univ m₁ (Finset.mem_univ i)
        have ha2 := Finset.add_sum_erase Finset.univ m₂ (Finset.mem_univ i)
        omega
      · have hfi := congrFun heq i
        simpa [Function.update_of_ne hij] using hfi
    · intro μ hμ
      rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag] at hμ
      obtain ⟨⟨hsum, _⟩, hlast⟩ := hμ
      refine ⟨Function.update μ j (μ j + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag]
        refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_, ?_⟩
        · have hupd := sum_update_add_eq μ j (μ j + 1)
          omega
        · rw [Function.update_of_ne hj.symm]
          exact hlast
        · simp
      · ext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    · intro _ _
      rfl

private lemma sum_geodeSlice_update_last (a n k : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑ m ∈ partFinset a n,
        if m ⟨2 * a - 1, by omega⟩ = k ∧ m ⟨2 * a - 1, by omega⟩ ≠ 0 then
          (-1 : ℚ) ^ partSize (Function.update m ⟨2 * a - 1, by omega⟩
              (m ⟨2 * a - 1, by omega⟩ - 1)) *
            (Nat.geode (twoAArity a)
              (tupleFinsupp (Function.update m ⟨2 * a - 1, by omega⟩
                (m ⟨2 * a - 1, by omega⟩ - 1))) : ℚ)
        else 0) =
      if k = 0 then 0 else geodeSlice a (n - 1) (k - 1) ha := by
  classical
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  split_ifs with hk0
  · subst hk0
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with hcond
    · omega
    · rfl
  · rw [← Finset.sum_filter, geodeSlice, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ Function.update m lastIdx (m lastIdx - 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag] at hm ⊢
      obtain ⟨⟨hsum, _⟩, hlast, hml⟩ := hm
      have hlast' : m lastIdx = k := hlast
      have hml' : m lastIdx ≠ 0 := hml
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · have hupd := sum_update_add_eq m lastIdx (m lastIdx - 1)
        omega
      · change Function.update m lastIdx (m lastIdx - 1) lastIdx = k - 1
        rw [Function.update_self]
        omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_filter] at hm₁ hm₂
      have hm1l : m₁ lastIdx = k := hm₁.2.1
      have hm2l : m₂ lastIdx = k := hm₂.2.1
      ext i
      by_cases hil : i = lastIdx
      · subst hil; omega
      · have hfi := congrFun heq i
        simpa [Function.update_of_ne hil] using hfi
    · intro μ hμ
      rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag] at hμ
      obtain ⟨⟨hsum, _⟩, hlast⟩ := hμ
      have hlast' : μ lastIdx = k - 1 := hlast
      refine ⟨Function.update μ lastIdx (μ lastIdx + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, partFinset_def, Finset.mem_piAntidiag]
        refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_, ?_⟩
        · have hupd := sum_update_add_eq μ lastIdx (μ lastIdx + 1)
          omega
        · change Function.update μ lastIdx (μ lastIdx + 1) lastIdx = k
          rw [Function.update_self]
          omega
        · change Function.update μ lastIdx (μ lastIdx + 1) lastIdx ≠ 0
          rw [Function.update_self]
          omega
      · ext i
        by_cases hil : i = lastIdx
        · subst hil; simp
        · simp [Function.update_of_ne hil]
    · intro _ _
      rfl

private lemma hcSlice_eq_geodeSlice_sub (a n k : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    hcSlice a n k ha =
      (if k = 0 then 0 else geodeSlice a (n - 1) (k - 1) ha) -
        (if k = n then 0 else geodeSlice a (n - 1) k ha) := by
  classical
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  let v : Fin (2 * a) → ℚ := fun j ↦ (alternSign a j : ℚ)
  have hseries := congrArg (MvPowerSeries.rescale v)
    (MvPowerSeries.hyperCatalanSeries_eq_one_add_sum_mul_geodeSeries (R := ℚ) (twoAArity a))
  rw [map_add, map_one, map_mul, map_sum] at hseries
  have hsumX :
      (∑ i : Fin (2 * a), MvPowerSeries.rescale v (MvPowerSeries.X i)) =
        ∑ i : Fin (2 * a), MvPowerSeries.C (v i) * MvPowerSeries.X i :=
    Finset.sum_congr rfl fun i _ ↦ rescale_X_eq v i
  rw [hsumX] at hseries
  have hterm : ∀ m ∈ partFinset a n,
      (if m lastIdx = k then
        (-1 : ℚ) ^ partSize m * (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
      else 0) =
      ∑ j : Fin (2 * a),
        v j * (if m lastIdx = k ∧ m j ≠ 0 then
          (-1 : ℚ) ^ partSize (Function.update m j (m j - 1)) *
            (Nat.geode (twoAArity a) (tupleFinsupp (Function.update m j (m j - 1))) : ℚ)
        else 0) := by
    intro m hm
    have hsum : ∑ i : Fin (2 * a), m i = n := (Finset.mem_piAntidiag.mp hm).1
    have hdne : tupleFinsupp m ≠ 0 := by
      intro h0
      have h0j : ∀ j, m j = 0 := fun j ↦ by
        have := congrArg (fun f : Fin (2 * a) →₀ ℕ ↦ f j) h0
        simpa [tupleFinsupp_apply] using this
      simp [h0j] at hsum
      omega
    have hcoef := congrArg (MvPowerSeries.coeff (tupleFinsupp m)) hseries
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_hyperCatalanSeries,
      prod_alternSign_tupleFinsupp, map_add, MvPowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdne), zero_add,
      coeff_sum_C_mul_X_mul] at hcoef
    by_cases hml : m lastIdx = k
    · simp only [hml, ↓reduceIte, true_and]
      rw [hcoef]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tupleFinsupp_apply]
      by_cases hmj : m j = 0
      · simp [hmj]
      · simp only [hmj, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [tupleFinsupp_sub_single_eq m j, MvPowerSeries.coeff_rescale,
          MvPowerSeries.coeff_geodeSeries, prod_alternSign_tupleFinsupp]
    · simp only [hml, ↓reduceIte, false_and]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _
  rw [hcSlice, Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * a)))
    (fun j ↦ v j * ∑ m ∈ partFinset a n,
      if m lastIdx = k ∧ m j ≠ 0 then
        (-1 : ℚ) ^ partSize (Function.update m j (m j - 1)) *
          (Nat.geode (twoAArity a) (tupleFinsupp (Function.update m j (m j - 1))) : ℚ)
      else 0)
    (Finset.mem_univ lastIdx)
  have herase' :
      (∑ j ∈ (Finset.univ : Finset (Fin (2 * a))).erase lastIdx,
          v j * ∑ m ∈ partFinset a n,
            if m lastIdx = k ∧ m j ≠ 0 then
              (-1 : ℚ) ^ partSize (Function.update m j (m j - 1)) *
                (Nat.geode (twoAArity a) (tupleFinsupp (Function.update m j (m j - 1))) : ℚ)
            else 0) =
        (∑ j ∈ (Finset.univ : Finset (Fin (2 * a))).erase lastIdx, v j) *
          (if k = n then 0 else geodeSlice a (n - 1) k ha) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
    rw [sum_geodeSlice_update_erase a n k ha hn j hjne]
  have hvlast : v lastIdx = 1 := by
    dsimp [v, lastIdx]
    rw [alternSign_cast]
    have hexp : 2 * a - 1 + 1 = 2 * a := by omega
    rw [hexp, pow_mul]
    norm_num
  have hsum_er :
      ∑ j ∈ (Finset.univ : Finset (Fin (2 * a))).erase lastIdx, v j = -1 :=
    sum_alternSign_erase_last a ha
  rw [← herase, herase', hvlast, one_mul, sum_geodeSlice_update_last a n k ha hn, hsum_er]
  ring

private lemma geodeSlice_eq_neg_sum_hcSlice (a n i : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hi : i < n) :
    geodeSlice a (n - 1) i ha = -∑ k ∈ Finset.range (i + 1), hcSlice a n k ha := by
  induction i with
  | zero =>
    have h0 := hcSlice_eq_geodeSlice_sub a n 0 ha hn
    simp only [↓reduceIte, Nat.ne_of_lt hi, zero_sub] at h0
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    linarith
  | succ i ih =>
    have hsum := Finset.sum_range_succ (fun k ↦ hcSlice a n k ha) (i + 1)
    rw [hsum, neg_add, ← ih (by omega), hcSlice_eq_geodeSlice_sub a n (i + 1) ha hn]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.ne_of_lt hi]
    ring

private lemma sum_hcSlice_eq_zero (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), hcSlice a n k ha = 0 := by
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [Finset.sum_range_succ]
  have hneg := geodeSlice_eq_neg_sum_hcSlice a n (n - 1) ha hn (by omega)
  rw [← hn1] at hneg
  have hge0 : ∑ k ∈ Finset.range n, hcSlice a n k ha = -geodeSlice a (n - 1) (n - 1) ha := by
    linarith
  rw [hge0, hcSlice_eq_geodeSlice_sub a n n ha hn]
  simp only [Nat.ne_of_gt hn, ↓reduceIte, sub_zero, neg_add_cancel]

private lemma polyTwoAAlt_eq_sum_hcSlice (a n : ℕ) (ha : 1 ≤ a) (f t : ℚ) :
    polyTwoAAlt a n ha f t =
      ∑ k ∈ Finset.range (n + 1), hcSlice a n k ha * f ^ (n - k) * t ^ k := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  rw [polyTwoAAlt_def]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), hcSlice a n k ha * f ^ (n - k) * t ^ k =
        ∑ m ∈ partFinset a n,
          ∑ k ∈ Finset.range (n + 1),
            if m lastIdx = k then
              (-1 : ℚ) ^ partSize m *
                (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ) *
                f ^ (n - k) * t ^ k
            else 0 := by
    simp_rw [hcSlice, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ i : Fin (2 * a), m i = n := (Finset.mem_piAntidiag.mp hm).1
  have hle : m lastIdx ≤ n := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
  rw [Finset.sum_eq_single (m lastIdx)]
  · simp [tupleFinsupp, lastIdx]
  · intro k _ hkne
    simp [hkne.symm]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

/-! ### Polynomial division by $t -
  f$ and reduction to `\eqref{conj3claim}` (`geode.tex:320–342`) -/

/-- Vanishing of $P_{2a, n}(f, f)$ at $t = f$ for all `1 ≤ a` and `1 ≤ n` (`geode.tex:320–322`). -/
theorem polyTwoAAlt_self_eq_zero (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (f : ℚ) :
    polyTwoAAlt a n ha f f = 0 := by
  rw [polyTwoAAlt_eq_sum_hcSlice]
  have hpow :
      ∑ k ∈ Finset.range (n + 1), hcSlice a n k ha * f ^ (n - k) * f ^ k =
        f ^ n * ∑ k ∈ Finset.range (n + 1), hcSlice a n k ha := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      hcSlice a n k ha * f ^ (n - k) * f ^ k
        = hcSlice a n k ha * (f ^ (n - k) * f ^ k) := by ring
      _ = hcSlice a n k ha * f ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = f ^ n * hcSlice a n k ha := by ring
  rw [hpow, sum_hcSlice_eq_zero a n ha hn, mul_zero]

/-- Explicit factorization of $P_{2a, n}(f, t)$ by $t - f$ in terms of the degree-$(n - 1)$
alternating Geode coefficients (`geode.tex:320–328`):
$$P_{2a, n}(f, t) = (t - f) \sum_{i=0}^{n-1}
  \left(\sum_{\substack{m_1 + \cdots + m_{2a} = n - 1 \\ m_{2a} = i}}
    (-1)^{|\lambda|} G[m_1, \dots, m_{2a}]\right) f^{n - 1 - i} t^i.$$ -/
theorem polyTwoAAlt_eq_sub_mul_geode (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (f t : ℚ) :
    polyTwoAAlt a n ha f t =
      (t - f) * ∑ i ∈ Finset.range n,
        ∑ m ∈ partFinset a (n - 1),
          if m ⟨2 * a - 1, by omega⟩ = i then
            (-1 : ℚ) ^ partSize m *
              (Nat.geode (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ) *
              f ^ (n - 1 - i) * t ^ i
          else 0 := by
  let g : ℕ → ℚ := fun i ↦ geodeSlice a (n - 1) i ha
  have hquot :
      (∑ i ∈ Finset.range n,
          ∑ m ∈ partFinset a (n - 1),
            if m ⟨2 * a - 1, by omega⟩ = i then
              (-1 : ℚ) ^ partSize m *
                (Nat.geode (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ) *
                f ^ (n - 1 - i) * t ^ i
            else 0) =
        ∑ i ∈ Finset.range n, g i * f ^ (n - 1 - i) * t ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g, geodeSlice, tupleFinsupp]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hquot, polyTwoAAlt_eq_sum_hcSlice]
  have h1 :
      t * ∑ i ∈ Finset.range n, g i * f ^ (n - 1 - i) * t ^ i =
        ∑ k ∈ Finset.range (n + 1), (if k = 0 then 0 else g (k - 1)) * f ^ (n - k) * t ^ k := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ, show n - (k + 1) = n - 1 - k by omega]
    ring
  have h2 :
      f * ∑ i ∈ Finset.range n, g i * f ^ (n - 1 - i) * t ^ i =
        ∑ k ∈ Finset.range (n + 1), (if k = n then 0 else g k) * f ^ (n - k) * t ^ k := by
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [Nat.ne_of_lt hkn, ↓reduceIte]
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
    ring
  rw [sub_mul, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hcSlice_eq_geodeSlice_sub a n k ha hn]
  dsimp [g]
  ring

/-- Polynomial division identity for $P_{2a, n}(f, t)$ matching `geode.tex:320–328`:
$$P_{2a, n}(f, t) = (t - f) \sum_{i=0}^{n-1}
  \sum_{\substack{m_1 + \cdots + m_{2a} = n \\ 0 \le m_{2a} \le i}}
    (-1)^{1 + |\lambda|} C[m_1, \dots, m_{2a}]\, f^{n - 1 - i} t^i.$$ -/
theorem polyTwoAAlt_eq_sub_mul_double_sum (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (f t : ℚ) :
    polyTwoAAlt a n ha f t =
      (t - f) * ∑ i ∈ Finset.range n,
        ∑ m ∈ partFinset a n,
          if m ⟨2 * a - 1, by omega⟩ ≤ i then
            (-1 : ℚ) ^ (1 + partSize m) *
              (Nat.hyperCatalan (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ) *
              f ^ (n - 1 - i) * t ^ i
          else 0 := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  rw [polyTwoAAlt_eq_sub_mul_geode a n ha hn f t]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hlhs :
      (∑ m ∈ partFinset a (n - 1),
          if m lastIdx = i then
            (-1 : ℚ) ^ partSize m *
              (Nat.geode (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ) *
              f ^ (n - 1 - i) * t ^ i
          else 0) =
        geodeSlice a (n - 1) i ha * f ^ (n - 1 - i) * t ^ i := by
    dsimp [geodeSlice, tupleFinsupp]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  have hrhs :
      (∑ m ∈ partFinset a n,
          if m lastIdx ≤ i then
            (-1 : ℚ) ^ (1 + partSize m) *
              (Nat.hyperCatalan (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ) *
              f ^ (n - 1 - i) * t ^ i
          else 0) =
        (-∑ k ∈ Finset.range (i + 1), hcSlice a n k ha) * f ^ (n - 1 - i) * t ^ i := by
    have hsum_k :
        (∑ k ∈ Finset.range (i + 1), hcSlice a n k ha) =
          ∑ m ∈ partFinset a n,
            if m lastIdx ≤ i then
              (-1 : ℚ) ^ partSize m *
                (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
            else 0 := by
      dsimp [hcSlice]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hle : m lastIdx ≤ i
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (m lastIdx)]
        · simp [lastIdx]
        · intro k _ hkne
          have hne : m ⟨2 * a - 1, by omega⟩ ≠ k := hkne.symm
          simp [hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      · simp only [hle, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : m ⟨2 * a - 1, by omega⟩ ≠ k := by dsimp [lastIdx] at hle; omega
        simp [hne]
    rw [hsum_k, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · dsimp [tupleFinsupp]
      rw [pow_add, pow_one]
      ring
    · ring
  rw [hlhs, hrhs, geodeSlice_eq_neg_sum_hcSlice a n i ha hn hin]

/-- Reduction of the degree-`(n - 1)` alternating $2a$-variate Geode sum to the left-hand side of
`\eqref{conj3claim}` (`geode.tex:329–342`) for all `1 ≤ a` and `1 ≤ n`:
$$\sum_{\substack{m_1 + \cdots + m_{2a} = n - 1}} (-1)^{|\lambda|} G[m_1, \dots, m_{2a}]
  = \sum_{\substack{\lambda \in \mathcal{P} \\ \ell(\lambda) = n \\ \lambda_1 \le 2a}}
    (-1)^{1 + |\lambda|} \frac{(n - m_{2a}) \binom{n}{m_1, \dots, m_{2a}}
      \binom{|\lambda| + n + 1}{|\lambda| + 1}}{|\lambda| + n + 1}.$$ -/
theorem geode_twoA_alt_sum_eq_conj3_claim_lhs (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑ m ∈ partFinset a (n - 1),
        (-1 : ℚ) ^ partSize m *
          (Nat.geode (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ)) =
      ∑ m ∈ partFinset a n,
        (-1 : ℚ) ^ (1 + partSize m) *
          ((n - m ⟨2 * a - 1, by omega⟩ : ℕ) : ℚ) * (partMult m : ℚ) *
          (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
          ((partSize m + n + 1 : ℕ) : ℚ) := by
  let lastIdx : Fin (2 * a) := ⟨2 * a - 1, by omega⟩
  have h1 :
      (∑ m ∈ partFinset a (n - 1),
          (-1 : ℚ) ^ partSize m *
            (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ)) =
        ∑ i ∈ Finset.range n,
          ∑ m ∈ partFinset a (n - 1),
            if m lastIdx = i then
              (-1 : ℚ) ^ partSize m *
                (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ) *
                (1 : ℚ) ^ (n - 1 - i) * (1 : ℚ) ^ i
            else 0 := by
    simp only [one_pow, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsum : ∑ j : Fin (2 * a), m j = n - 1 := (Finset.mem_piAntidiag.mp hm).1
    have hle : m lastIdx < n := by
      have hle' : m lastIdx ≤ ∑ j : Fin (2 * a), m j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ lastIdx)
      omega
    rw [Finset.sum_eq_single (m lastIdx)]
    · simp
    · intro i _ hine
      simp [hine.symm]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hle)
  have h_eq_double :
      (∑ i ∈ Finset.range n,
          ∑ m ∈ partFinset a (n - 1),
            if m lastIdx = i then
              (-1 : ℚ) ^ partSize m *
                (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ) *
                (1 : ℚ) ^ (n - 1 - i) * (1 : ℚ) ^ i
            else 0) =
        ∑ i ∈ Finset.range n,
          ∑ m ∈ partFinset a n,
            if m lastIdx ≤ i then
              (-1 : ℚ) ^ (1 + partSize m) *
                (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
            else 0 := by
    have hgeode_i : ∀ i ∈ Finset.range n,
        (∑ m ∈ partFinset a (n - 1),
            if m lastIdx = i then
              (-1 : ℚ) ^ partSize m *
                (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ) *
                (1 : ℚ) ^ (n - 1 - i) * (1 : ℚ) ^ i
            else 0) =
          geodeSlice a (n - 1) i ha := by
      intro i _
      dsimp [geodeSlice]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    have hhc_i : ∀ i ∈ Finset.range n,
        (∑ m ∈ partFinset a n,
            if m lastIdx ≤ i then
              (-1 : ℚ) ^ (1 + partSize m) *
                (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
            else 0) =
          -∑ k ∈ Finset.range (i + 1), hcSlice a n k ha := by
      intro i _
      dsimp [hcSlice]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hle : m lastIdx ≤ i
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (m lastIdx)]
        · simp only [lastIdx, ↓reduceIte, pow_add, pow_one]
          ring
        · intro k _ hkne
          have hne : m ⟨2 * a - 1, by omega⟩ ≠ k := hkne.symm
          simp [hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        · simp
        · intro k hk
          have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne : m ⟨2 * a - 1, by omega⟩ ≠ k := by dsimp [lastIdx] at hle; omega
          simp [hne]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hgeode_i i hi, hhc_i i hi,
      geodeSlice_eq_neg_sum_hcSlice a n i ha hn (Finset.mem_range.mp hi)]
  change (∑ m ∈ partFinset a (n - 1),
      (-1 : ℚ) ^ partSize m * (Nat.geode (twoAArity a) (tupleFinsupp m) : ℚ)) = _
  rw [h1, h_eq_double, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ j : Fin (2 * a), m j = n := (Finset.mem_piAntidiag.mp hm).1
  have hcount :
      (∑ i ∈ Finset.range n,
          if m lastIdx ≤ i then
            (-1 : ℚ) ^ (1 + partSize m) *
              (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)
          else 0) =
        ((n - m lastIdx : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (1 + partSize m) *
            (Nat.hyperCatalan (twoAArity a) (tupleFinsupp m) : ℚ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilter :
        (Finset.range n).filter (fun i ↦ m lastIdx ≤ i) = Finset.Ico (m lastIdx) n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfilter, Nat.card_Ico]
  rw [hcount]
  dsimp [tupleFinsupp]
  rw [hyperCatalan_twoA_eq_rat a m]
  have hrel :
      1 + ∑ j : Fin (2 * a), ((j : ℕ) + 2) * m j = partSize m + n + 1 := by
    have hsplit :
        ∑ j : Fin (2 * a), ((j : ℕ) + 2) * m j =
          (∑ j : Fin (2 * a), ((j : ℕ) + 1) * m j) + ∑ j : Fin (2 * a), m j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hsum, ← partSize_def]
    omega
  rw [hrel, ← partSize_def, ← partMult_def]
  change _ =
    (-1 : ℚ) ^ (1 + partSize m) * ((n - m lastIdx : ℕ) : ℚ) * (partMult m : ℚ) *
      (((partSize m + n + 1).choose (partSize m + 1) : ℕ) : ℚ) /
      ((partSize m + n + 1 : ℕ) : ℚ)
  have hadd1 : 1 + partSize m = partSize m + 1 := Nat.add_comm 1 (partSize m)
  simp only [hadd1]
  ring

/-- Evaluation of the degree-`(n - 1)` alternating $2a$-variate Geode sum to $a^{n - 1}$ for all
`1 ≤ a` and `1 ≤ n` (`geode.tex:329–342`), combining `geode_twoA_alt_sum_eq_conj3_claim_lhs`
with `conj3_claim`. -/
theorem geode_twoA_alt_sum_eq_pow (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) :
    (∑ m ∈ partFinset a (n - 1),
        (-1 : ℚ) ^ partSize m *
          (Nat.geode (twoAArity a) (∑ j : Fin (2 * a), Finsupp.single j (m j)) : ℚ)) =
      (a : ℚ) ^ (n - 1) := by
  rw [geode_twoA_alt_sum_eq_conj3_claim_lhs a n ha hn]
  exact conj3_claim a n ha hn

/-- Verification that at `a = 1`, the $2a$-variate alternating Geode sum coincides termwise with
the `G12` alternating sum in `conj3_a_eq_one_geode_sum` (`geode.tex:309–312`). -/
theorem geode_twoA_alt_sum_one_eq_conj3_a_eq_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ partFinset 1 (n - 1),
        (-1 : ℚ) ^ partSize m *
          (Nat.geode (twoAArity 1) (∑ j : Fin (2 * 1), Finsupp.single j (m j)) : ℚ)) =
      ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (n - 1 - k) * (G12 (n - 1 - k) k : ℚ) := by
  rw [geode_twoA_alt_sum_eq_pow 1 n le_rfl hn, conj3_a_eq_one_geode_sum n hn, Nat.cast_one,
    one_pow]

end Papers.arxiv_2506_17862
