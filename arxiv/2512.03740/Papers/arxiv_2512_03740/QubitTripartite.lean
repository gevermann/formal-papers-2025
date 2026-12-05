module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Štrekelj, "Quantum Max Cut for complete
   tripartite graphs", arXiv:2512.03740 (v1), https://arxiv.org/abs/2512.03740. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03740.MinimalTableau

/-!
# Maximal-Height Reduction and Complete Qubit ($d = 2$) Optimization for $K_{p,q,r}$

Combinatorial maximization of the tripartite Quantum Max-$d$-Cut objective $\Xi(\lambda,\mu,\nu,
\zeta)$ for maximal-height reduction ($d \in \{2, 3\}$) and the complete qubit ($d = 2$) regime in
*Quantum Max Cut for complete tripartite graphs* (`arXiv:2512.03740v1`): strict height improvement
for $\mathrm{ht}(\lambda) < d$, the optimal qubit partition `optimalQubitPartition` with closed
formulas, and Robin Hood Stages (a) and (b) establishing global maximization and uniqueness.

## Main declarations
- `exists_height_two_gt_xiValue_of_height_lt`, `exists_height_three_gt_xiValue_of_height_lt`,
  `exists_max_height_gt_xiValue`
- `optimalQubitPartition`, `partitionHeight_optimalQubitPartition`,
  `isValidLRTuple_optimalQubitPartition`
- `xiValue_optimalQubitPartition_of_ge`, `xiValue_optimalQubitPartition_of_lt_even`,
  `xiValue_optimalQubitPartition_of_lt_odd`
- `exists_row_two_black_chain_ge_xiValue`, `xiValue_row_two_black_chain_le_optimalQubitPartition`,
  `xiValue_le_optimalQubitPartition`, `xiValue_eq_optimalQubitPartition_iff`

## Source correspondence
Source file: `swaps2.tex` (`arXiv:2512.03740v1`)
- `\label{le:maxd}` (`swaps2.tex:578-609`): `exists_height_two_gt_xiValue_of_height_lt`,
  `exists_height_three_gt_xiValue_of_height_lt`, `exists_max_height_gt_xiValue`.
- `\label{th:main}`(a) & `\label{sec:d2}` (`swaps2.tex:562-568, 612, 623-625, 632-669`):
  `optimalQubitPartition`,
  `partitionHeight_optimalQubitPartition`, `isValidLRTuple_optimalQubitPartition`,
  `xiValue_optimalQubitPartition_of_ge`, `xiValue_optimalQubitPartition_of_lt_even`,
  `xiValue_optimalQubitPartition_of_lt_odd`, `exists_row_two_black_chain_ge_xiValue`,
  `xiValue_row_two_black_chain_le_optimalQubitPartition`, `xiValue_le_optimalQubitPartition`,
  `xiValue_eq_optimalQubitPartition_iff`.

## Formalization Notes
- For $d = 2$ and $p < q + r$, substituting the balanced two-row partition into the unscaled
  display `\eqref{eq:Xi}` led `swaps2.tex:293-294, 567` to print $4k^2 - 1$ ($n = 2k$) and
  $4k(k + 1) - 3$ ($n = 2k + 1$); the exact values of $\Xi = \eta_\lambda$ are $2k(k + 1)$ and
  $2k(k + 2)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_03740

/-! ### Section 1: Two-row and three-row minimal-chain helpers -/

private abbrev p2 {m : ℕ} (a b : ℕ) (hba : b ≤ a) (hm : a + b + 0 = m) : m.Partition :=
  threeRowPartition a b 0 hba (Nat.zero_le b) hm

private theorem threeRow_le {m₁ m₂ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hcb₁ : c₁ ≤ b₁} {hm₁ : a₁ + b₁ + c₁ = m₁}
    {hba₂ : b₂ ≤ a₂} {hcb₂ : c₂ ≤ b₂} {hm₂ : a₂ + b₂ + c₂ = m₂}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    YoungDiagram.ofPartition (threeRowPartition a₁ b₁ c₁ hba₁ hcb₁ hm₁) ≤
      YoungDiagram.ofPartition (threeRowPartition a₂ b₂ c₂ hba₂ hcb₂ hm₂) := by
  simpa using ⟨ha, hb, hc⟩

private theorem twoRow_le_pair {m₁ m₂ a₁ b₁ a₂ b₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hm₁ : a₁ + b₁ + 0 = m₁} {hba₂ : b₂ ≤ a₂} {hm₂ : a₂ + b₂ + 0 = m₂}
    (h : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (p2 a₂ b₂ hba₂ hm₂)) : a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  have h' := threeRowDiagram_le_iff.mp (by simpa only [ofPartition_threeRowPartition] using h)
  exact ⟨h'.1, h'.2.1⟩

private theorem eq_threeRow_zero_of_height_le_two {m : ℕ} {lam : m.Partition}
    (h : partitionHeight lam ≤ 2) :
    ∃ (a b : ℕ) (hba : b ≤ a) (hm : a + b + 0 = m),
      a = (YoungDiagram.ofPartition lam).rowLen 0 ∧
      b = (YoungDiagram.ofPartition lam).rowLen 1 ∧ lam = p2 a b hba hm := by
  have h3 : partitionHeight lam ≤ 3 := h.trans (by omega)
  have hp := eq_threeRowPartition_of_height_le_three h3
  have hsum := rowLen_sum_of_height_le_three h3
  rw [partitionHeight_def] at h
  have hr2 : (YoungDiagram.ofPartition lam).rowLen 2 = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le h
  refine ⟨(YoungDiagram.ofPartition lam).rowLen 0, (YoungDiagram.ofPartition lam).rowLen 1,
    (YoungDiagram.ofPartition lam).rowLen_anti 0 1 (by omega), by omega, rfl, rfl, ?_⟩
  conv_lhs => rw [hp]
  rw [threeRowPartition_eq_iff]; exact ⟨rfl, rfl, hr2⟩

private theorem eq_indiscrete_of_height_le_two_of_cliqueEigenvalue_eq_zero {m : ℕ}
    {lam : m.Partition} (hht : partitionHeight lam ≤ 2) (h0 : cliqueEigenvalue lam = 0) :
    lam = Nat.Partition.indiscrete m := by
  obtain ⟨a, b, hba, hm, -, -, rfl⟩ := eq_threeRow_zero_of_height_le_two hht
  rw [cliqueEigenvalue_threeRowPartition_zero] at h0
  have hb0 : b = 0 := by nlinarith
  subst b
  have ha : a = m := by omega
  subst a
  exact threeRowPartition_zero_zero m

private theorem two_mul_sub_strictMono {n x y : ℕ} (hxy : x < y) (hy : 2 * y ≤ n) :
    2 * (x : ℤ) * (((n - x : ℕ) : ℤ) + 1) < 2 * (y : ℤ) * (((n - y : ℕ) : ℤ) + 1) := by
  have hx' : ((n - x : ℕ) : ℤ) = (n : ℤ) - x := by omega
  have hy' : ((n - y : ℕ) : ℤ) = (n : ℤ) - y := by omega
  rw [hx', hy']; nlinarith

private theorem two_mul_sub_mono {n x y : ℕ} (hxy : x ≤ y) (hy : 2 * y ≤ n) :
    2 * (x : ℤ) * (((n - x : ℕ) : ℤ) + 1) ≤ 2 * (y : ℤ) * (((n - y : ℕ) : ℤ) + 1) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (two_mul_sub_strictMono hlt hy).le

private theorem minimalLR_twoRow_eq {a b a₁ b₁ a₂ b₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hm₁ : a₁ + b₁ + 0 = a} {hba₂ : b₂ ≤ a₂} {hm₂ : a₂ + b₂ + 0 = a + b}
    (hle : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (p2 a₂ b₂ hba₂ hm₂)) :
    let k := b₂ - min b₂ a₁
    ∃ (hk : k ≤ b - k) (hsum : (b - k) + k + 0 = b),
      minimalLRPartition (p2 a₁ b₁ hba₁ hm₁) (p2 a₂ b₂ hba₂ hm₂) hle = p2 (b - k) k hk hsum := by
  have := twoRow_le_pair hle
  intro k
  exact ⟨by omega, by omega,
    minimalLRPartition_threeRowPartition_eq hle (by omega) (by omega) (by omega)⟩

private theorem cliqueEigenvalue_minimalLR_twoRow_le_and_eq
    {a b a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : ℕ}
    {hba₁ : b₁ ≤ a₁} {hm₁ : a₁ + b₁ + 0 = a} {hba₂ : b₂ ≤ a₂} {hm₂ : a₂ + b₂ + 0 = a + b}
    {hba₁' : b₁' ≤ a₁'} {hm₁' : a₁' + b₁' + 0 = a}
    {hba₂' : b₂' ≤ a₂'} {hm₂' : a₂' + b₂' + 0 = a + b}
    (hle : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (p2 a₂ b₂ hba₂ hm₂))
    (hle' : YoungDiagram.ofPartition (p2 a₁' b₁' hba₁' hm₁') ≤
      YoungDiagram.ofPartition (p2 a₂' b₂' hba₂' hm₂'))
    (hk_le : b₂' - min b₂' a₁' ≤ b₂ - min b₂ a₁) :
    cliqueEigenvalue (minimalLRPartition _ _ hle') ≤
      cliqueEigenvalue (minimalLRPartition _ _ hle) ∧
    (cliqueEigenvalue (minimalLRPartition _ _ hle') =
      cliqueEigenvalue (minimalLRPartition _ _ hle) →
      minimalLRPartition _ _ hle = minimalLRPartition _ _ hle') := by
  obtain ⟨hk, _, hr⟩ := minimalLR_twoRow_eq hle
  obtain ⟨hk', _, hr'⟩ := minimalLR_twoRow_eq hle'
  rw [hr, hr', cliqueEigenvalue_threeRowPartition_zero, cliqueEigenvalue_threeRowPartition_zero]
  refine ⟨two_mul_sub_mono hk_le (by omega), fun heq ↦ ?_⟩
  have hk_eq : b₂' - min b₂' a₁' = b₂ - min b₂ a₁ := by
    by_contra hne
    exact (two_mul_sub_strictMono (lt_of_le_of_ne hk_le hne) (by omega)).ne heq
  rw [threeRowPartition_eq_iff]; exact ⟨by omega, hk_eq.symm, rfl⟩

private theorem minimalLR_twoRow_eq_indiscrete {a b a₁ b₁ a₂ b₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hm₁ : a₁ + b₁ + 0 = a} {hba₂ : b₂ ≤ a₂} {hm₂ : a₂ + b₂ + 0 = a + b}
    (hle : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (p2 a₂ b₂ hba₂ hm₂)) (hb : b₂ ≤ a₁) :
    minimalLRPartition (p2 a₁ b₁ hba₁ hm₁) (p2 a₂ b₂ hba₂ hm₂) hle =
      Nat.Partition.indiscrete b := by
  have := twoRow_le_pair hle
  rw [← threeRowPartition_zero_zero b]
  exact minimalLRPartition_threeRowPartition_eq hle (by omega) (by omega) (by omega)

private theorem minimalLR_height_one_chain_eq_indiscrete {p q r : ℕ}
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hvalid : IsValidLRTuple lam mu nu zeta) (hht : partitionHeight lam ≤ 1) :
    lam = Nat.Partition.indiscrete (p + q + r) ∧ mu = Nat.Partition.indiscrete p ∧
      nu = Nat.Partition.indiscrete q ∧ zeta = Nat.Partition.indiscrete r ∧
      xiValue lam mu nu zeta = 0 := by
  obtain ⟨hmu, hnu, hze⟩ := subpartitions_of_isValidLRTuple hvalid
  have hlam_eq := eq_indiscrete_of_height_le_one hht
  have hmu_eq :=
    eq_indiscrete_of_height_le_one ((partitionHeight_le_of_isSubpartition hmu).trans hht)
  have hnu_eq :=
    eq_indiscrete_of_height_le_one ((partitionHeight_le_of_isSubpartition hnu).trans hht)
  have hze_eq :=
    eq_indiscrete_of_height_le_one ((partitionHeight_le_of_isSubpartition hze).trans hht)
  refine ⟨hlam_eq, hmu_eq, hnu_eq, hze_eq, ?_⟩
  rw [hlam_eq, hmu_eq, hnu_eq, hze_eq, xiValue_indiscrete, cliqueEigenvalue_indiscrete]

/-! ### Section 2: Strict improvement to maximal height $d \in \{2, 3\}$ -/

/-- For $p \ge q \ge r > 0$, any valid Littlewood–Richardson tuple $(\lambda, \mu, \nu, \zeta)$
with $\mathrm{ht}(\lambda) < 2$ is strictly dominated in `xiValue` by a valid tuple of height $2$
obtained by moving one black box to row $2$. -/
theorem exists_height_two_gt_xiValue_of_height_lt {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hvalid : IsValidLRTuple lam mu nu zeta) (hht : partitionHeight lam < 2) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = 2 ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue lam mu nu zeta < xiValue lam' mu' nu' zeta' := by
  have hp : 0 < p := hr.trans_le (hqr.trans hpq)
  have hq : 0 < q := hr.trans_le hqr
  obtain ⟨-, -, -, -, hxi0⟩ := minimalLR_height_one_chain_eq_indiscrete hvalid (by omega)
  have h1 := threeRow_le (m₁ := p) (m₂ := p + q) (a₁ := p) (b₁ := 0) (c₁ := 0)
    (a₂ := p + q) (b₂ := 0) (c₂ := 0) (hba₁ := Nat.zero_le p) (hcb₁ := le_rfl)
    (hm₁ := by omega) (hba₂ := Nat.zero_le _) (hcb₂ := le_rfl) (hm₂ := by omega)
    (by omega) le_rfl le_rfl
  have h2 := threeRow_le (m₁ := p + q) (m₂ := p + q + r) (a₁ := p + q) (b₁ := 0) (c₁ := 0)
    (a₂ := p + q + r - 1) (b₂ := 1) (c₂ := 0) (hba₁ := Nat.zero_le _) (hcb₁ := le_rfl)
    (hm₁ := by omega) (hba₂ := by omega) (hcb₂ := Nat.zero_le 1) (hm₂ := by omega)
    (by omega) (Nat.zero_le 1) le_rfl
  refine ⟨p2 (p + q + r - 1) 1 (by omega) (by omega), Nat.Partition.indiscrete p,
    Nat.Partition.indiscrete q, Nat.Partition.indiscrete r, by simp [p2], ?_, ?_⟩
  · rw [← threeRowPartition_zero_zero p, ← minimalLR_twoRow_eq_indiscrete h1 (by omega),
      ← minimalLR_twoRow_eq_indiscrete h2 (by omega)]
    exact isValidLRTuple_minimalLRPartition _ _ _ h1 h2
  · rw [hxi0, xiValue_indiscrete, cliqueEigenvalue_threeRowPartition_zero]; omega

private theorem cliqueEigenvalue_minimalLR_move_row2_to_row3 {a b a₁ b₁ a₂ b₂ : ℕ}
    {hba₁ : b₁ ≤ a₁} {hm₁ : a₁ + b₁ + 0 = a} {hba₂ : b₂ ≤ a₂} {hm₂ : a₂ + b₂ + 0 = a + b}
    {hb₂' : b₂ - 1 ≤ a₂} {hc₂' : 1 ≤ b₂ - 1} {hm₂' : a₂ + (b₂ - 1) + 1 = a + b}
    (hb₁_pos : 0 < b₁)
    (hle : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (p2 a₂ b₂ hba₂ hm₂))
    (hle' : YoungDiagram.ofPartition (p2 a₁ b₁ hba₁ hm₁) ≤
      YoungDiagram.ofPartition (threeRowPartition a₂ (b₂ - 1) 1 hb₂' hc₂' hm₂')) :
    cliqueEigenvalue (minimalLRPartition _ _ hle') ≤
      cliqueEigenvalue (minimalLRPartition _ _ hle) := by
  have hle_ab : a₁ ≤ a₂ ∧ b₁ ≤ b₂ - 1 := by
    have := threeRowDiagram_le_iff.mp (by simpa only [ofPartition_threeRowPartition] using hle')
    exact ⟨this.1, this.2.1⟩
  obtain ⟨hk, _, hr⟩ := minimalLR_twoRow_eq hle
  set k' := (b₂ - 1) - min (b₂ - 1) a₁
  have hmin' : minimalLRPartition _ _ hle' = p2 (b - k') k' (by omega) (by omega) :=
    minimalLRPartition_threeRowPartition_eq hle' (by omega) (by omega) (by omega)
  rw [hmin', hr, cliqueEigenvalue_threeRowPartition_zero, cliqueEigenvalue_threeRowPartition_zero]
  exact two_mul_sub_mono (by omega) (by omega)

private theorem cliqueEigenvalue_move_row1_to_row3 {m l₀ l₁ : ℕ}
    (hl₁₀ : l₁ ≤ l₀) (hl_sum : l₀ + l₁ + 0 = m)
    {hba' : l₁ ≤ l₀ - 1} {hc' : 1 ≤ l₁} {hm' : l₀ - 1 + l₁ + 1 = m} :
    cliqueEigenvalue (threeRowPartition (l₀ - 1) l₁ 1 hba' hc' hm') =
      cliqueEigenvalue (p2 l₀ l₁ hl₁₀ hl_sum) + 2 * (l₀ : ℤ) + 2 := by
  simp only [p2, cliqueEigenvalue_threeRowPartition]
  have hl₀' : ((l₀ - 1 : ℕ) : ℤ) = (l₀ : ℤ) - 1 := by omega
  rw [hl₀']; ring

private theorem cliqueEigenvalue_move_row2_to_row3 {m l₀ l₁ : ℕ}
    (hl₁₀ : l₁ ≤ l₀) (hl_sum : l₀ + l₁ + 0 = m)
    {hba' : l₁ - 1 ≤ l₀} {hc' : 1 ≤ l₁ - 1} {hm' : l₀ + (l₁ - 1) + 1 = m} :
    cliqueEigenvalue (threeRowPartition l₀ (l₁ - 1) 1 hba' hc' hm') =
      cliqueEigenvalue (p2 l₀ l₁ hl₁₀ hl_sum) + 2 * (l₁ : ℤ) := by
  simp only [p2, cliqueEigenvalue_threeRowPartition]
  have hl₁' : ((l₁ - 1 : ℕ) : ℤ) = (l₁ : ℤ) - 1 := by omega
  rw [hl₁']; ring

private theorem exists_height_three_gt_of_row1_black_fixed {p q r m₀ m₁ t₀ l₀ l₁ : ℕ}
    {hm₁₀ : m₁ ≤ m₀} {hm_sum : m₀ + m₁ + 0 = p}
    {ht₁₀ : l₁ ≤ t₀} {ht_sum : t₀ + l₁ + 0 = p + q}
    {hl₁₀ : l₁ ≤ l₀} {hl_sum : l₀ + l₁ + 0 = p + q + r}
    (hr : 0 < r) (hl₁_pos : 0 < l₁)
    (h1 : YoungDiagram.ofPartition (p2 m₀ m₁ hm₁₀ hm_sum) ≤
      YoungDiagram.ofPartition (p2 t₀ l₁ ht₁₀ ht_sum))
    (h2 : YoungDiagram.ofPartition (p2 t₀ l₁ ht₁₀ ht_sum) ≤
      YoungDiagram.ofPartition (p2 l₀ l₁ hl₁₀ hl_sum)) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = 3 ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
        (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) < xiValue lam' mu' nu' zeta' := by
  have h2' : YoungDiagram.ofPartition (p2 t₀ l₁ ht₁₀ ht_sum) ≤
      YoungDiagram.ofPartition
        (threeRowPartition (l₀ - 1) l₁ 1 (by omega) (by omega)
          (show l₀ - 1 + l₁ + 1 = p + q + r by omega)) :=
    threeRow_le (by omega) le_rfl (Nat.zero_le 1)
  have hze0 := minimalLR_twoRow_eq_indiscrete h2 ht₁₀
  have hze' : minimalLRPartition _ _ h2' = Nat.Partition.indiscrete r := by
    rw [← threeRowPartition_zero_zero r]
    exact minimalLRPartition_threeRowPartition_eq h2' (by omega) (by omega) (by omega)
  refine ⟨_, _, minimalLRPartition _ _ h1, minimalLRPartition _ _ h2',
    by simp, isValidLRTuple_minimalLRPartition _ _ _ h1 h2', ?_⟩
  rw [xiValue_def, xiValue_def, hze0, hze', cliqueEigenvalue_indiscrete,
    cliqueEigenvalue_move_row1_to_row3 hl₁₀ hl_sum]
  have hl₀_pos : (0 : ℤ) < l₀ := by omega
  linarith only [hl₀_pos]

private theorem exists_height_three_gt_of_height_two {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hvalid : IsValidLRTuple lam mu nu zeta) (hht : partitionHeight lam = 2) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = 3 ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue lam mu nu zeta < xiValue lam' mu' nu' zeta' := by
  obtain ⟨tau, h1, h2, -, hxi_le⟩ := exists_minimal_chain_le_xiValue hvalid
  have hht_tau : partitionHeight tau ≤ 2 :=
    (partitionHeight_le_of_isSubpartition ((isSubpartition_iff tau lam).mpr h2)).trans hht.le
  have hht_mu : partitionHeight mu ≤ 2 :=
    (partitionHeight_le_of_isSubpartition ((isSubpartition_iff mu tau).mpr h1)).trans hht_tau
  obtain ⟨l₀, l₁, hl₁₀, hl_sum, -, -, hlam_eq⟩ := eq_threeRow_zero_of_height_le_two hht.le
  obtain ⟨t₀, t₁, ht₁₀, ht_sum, -, -, htau_eq⟩ := eq_threeRow_zero_of_height_le_two hht_tau
  obtain ⟨m₀, m₁, hm₁₀, hm_sum, -, -, hmu_eq⟩ := eq_threeRow_zero_of_height_le_two hht_mu
  subst lam tau mu
  have hl₁_pos : 0 < l₁ := by
    rw [p2, partitionHeight_threeRowPartition] at hht; split_ifs at hht <;> omega
  have h1_le := twoRow_le_pair h1
  have h2_le := twoRow_le_pair h2
  suffices ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = 3 ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
        (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) < xiValue lam' mu' nu' zeta' by
    obtain ⟨lam', mu', nu', zeta', hht', hv', hlt⟩ := this
    exact ⟨lam', mu', nu', zeta', hht', hv', hxi_le.trans_lt hlt⟩
  -- Case split on the color of the last cell `⋆ = (1, l₁ - 1)` in row 2
  by_cases ha : l₁ = m₁
  · -- Case (a): `⋆` is white (`l₁ = t₁ = m₁`); move one black box from row 1 to row 3
    have htl : t₁ = l₁ := by omega
    subst t₁
    exact exists_height_three_gt_of_row1_black_fixed hr hl₁_pos h1 h2
  · by_cases hb : t₁ < l₁
    · -- Case (b): `⋆` is black (`t₁ < l₁`)
      by_cases ht₁_pos : 0 < t₁
      · -- `⋆'' = (1, 0)` is white or grey (`0 < t₁`), covering both `l₁ - 1 < t₀` and
        -- `t₀ ≤ l₁ - 1`
        have h2' : YoungDiagram.ofPartition (p2 t₀ t₁ ht₁₀ ht_sum) ≤
            YoungDiagram.ofPartition (threeRowPartition l₀ (l₁ - 1) 1 (by omega) (by omega)
              (show l₀ + (l₁ - 1) + 1 = p + q + r by omega)) :=
          threeRow_le h2_le.1 (by omega) (Nat.zero_le 1)
        have hze_le := cliqueEigenvalue_minimalLR_move_row2_to_row3 ht₁_pos h2 h2'
        refine ⟨_, _, minimalLRPartition _ _ h1, minimalLRPartition _ _ h2',
          by simp, isValidLRTuple_minimalLRPartition _ _ _ h1 h2', ?_⟩
        rw [xiValue_def, xiValue_def, cliqueEigenvalue_move_row2_to_row3 hl₁₀ hl_sum]
        have hl₁_pos' : (0 : ℤ) < l₁ := by omega
        linarith only [hl₁_pos', hze_le]
      · -- `t₁ = 0` (`⋆''` is black, which forces `l₁ - 1 < t₀ = p + q`)
        have ht₁0 : t₁ = 0 := by omega
        subst t₁
        by_cases ht₀_lt : t₀ < l₀
        · -- Black box present in row 1: move one black box from row 1 to row 3
          have h2' : YoungDiagram.ofPartition (p2 t₀ 0 ht₁₀ ht_sum) ≤
              YoungDiagram.ofPartition (threeRowPartition (l₀ - 1) l₁ 1 (by omega) (by omega)
                (show l₀ - 1 + l₁ + 1 = p + q + r by omega)) :=
            threeRow_le (by omega) (Nat.zero_le l₁) (Nat.zero_le 1)
          have hze0 := minimalLR_twoRow_eq_indiscrete h2 (by omega)
          have hze' : minimalLRPartition _ _ h2' = p2 (r - 1) 1 (by omega) (by omega) :=
            minimalLRPartition_threeRowPartition_eq h2' (by omega) (by omega) (by omega)
          refine ⟨_, _, minimalLRPartition _ _ h1, minimalLRPartition _ _ h2',
            by simp, isValidLRTuple_minimalLRPartition _ _ _ h1 h2', ?_⟩
          have hr' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          have hce_r :
              cliqueEigenvalue (p2 (m := r) (r - 1) 1 (by omega) (by omega)) = 2 * (r : ℤ) := by
            rw [p2, cliqueEigenvalue_threeRowPartition_zero, hr']; ring
          have hrl₀ : (r : ℤ) < l₀ := by omega
          rw [xiValue_def, xiValue_def, hze0, hze', cliqueEigenvalue_indiscrete, hce_r,
            cliqueEigenvalue_move_row1_to_row3 hl₁₀ hl_sum]
          linarith only [hrl₀]
        · -- No black box in row 1 (`t₀ = l₀ = p + q`, `l₁ = r`): Robin Hood moves to `(p, q, r)`
          have hm₁0 : m₁ = 0 := by omega
          subst m₁
          have hm₀p : m₀ = p := by omega
          have ht₀pq : t₀ = p + q := by omega
          have hl₀pq : l₀ = p + q := by omega
          have hl₁r : l₁ = r := by omega
          subst m₀ t₀ l₀ l₁
          have hnu0 := minimalLR_twoRow_eq_indiscrete h1 (by omega)
          have hze0 := minimalLR_twoRow_eq_indiscrete h2 (by omega)
          have h1' : YoungDiagram.ofPartition (p2 (m := p) p 0 (Nat.zero_le p) (by omega)) ≤
              YoungDiagram.ofPartition (p2 (m := p + q) p q hpq (by omega)) :=
            threeRow_le le_rfl (Nat.zero_le q) le_rfl
          have h2' : YoungDiagram.ofPartition (p2 (m := p + q) p q hpq (by omega)) ≤
              YoungDiagram.ofPartition (threeRowPartition p q r hpq hqr rfl) :=
            threeRow_le le_rfl le_rfl (Nat.zero_le r)
          have hze' : minimalLRPartition _ _ h2' = Nat.Partition.indiscrete r := by
            rw [← threeRowPartition_zero_zero r]
            exact minimalLRPartition_threeRowPartition_eq h2' (by omega) (by omega) (by omega)
          refine ⟨threeRowPartition p q r hpq hqr rfl, Nat.Partition.indiscrete p,
            Nat.Partition.indiscrete q, Nat.Partition.indiscrete r, by simp [hr], ?_, ?_⟩
          · rw [← threeRowPartition_zero_zero p, ← minimalLR_twoRow_eq_indiscrete h1' hpq, ← hze']
            exact isValidLRTuple_minimalLRPartition _ _ _ h1' h2'
          · have hmu_ind : p2 p 0 hm₁₀ hm_sum = Nat.Partition.indiscrete p :=
              threeRowPartition_zero_zero p
            rw [hnu0, hze0, hmu_ind, xiValue_indiscrete, xiValue_indiscrete, p2,
              cliqueEigenvalue_threeRowPartition, cliqueEigenvalue_threeRowPartition]
            push_cast
            have hdiff :
                (((p : ℤ) + q + r) ^ 2 + 5 -
                    ((p : ℤ) ^ 2 + ((q : ℤ) - 1) ^ 2 + ((r : ℤ) - 2) ^ 2)) -
                  (((p : ℤ) + q + r) ^ 2 + 5 -
                    (((p : ℤ) + q) ^ 2 + ((r : ℤ) - 1) ^ 2 + ((0 : ℤ) - 2) ^ 2)) =
                2 * (p : ℤ) * q + 2 * q + 2 * r := by ring
            have hr_pos : (0 : ℤ) < r := Nat.cast_pos.mpr hr
            have hpos : (0 : ℤ) < 2 * (p : ℤ) * q + 2 * q + 2 * r := by positivity
            linarith only [hdiff, hpos]
    · -- Case (c): `⋆` is grey (`m₁ < l₁` and `t₁ = l₁`)
      have htl : t₁ = l₁ := by omega
      subst t₁
      by_cases hm₁_pos : 0 < m₁
      · -- `⋆'' = (1, 0)` is white (`0 < m₁ < l₁`, covering both `l₁ - 1 < m₀` and `m₀ ≤ l₁ - 1`)
        have h1' : YoungDiagram.ofPartition (p2 m₀ m₁ hm₁₀ hm_sum) ≤
            YoungDiagram.ofPartition (threeRowPartition t₀ (l₁ - 1) 1 (by omega) (by omega)
              (show t₀ + (l₁ - 1) + 1 = p + q by omega)) :=
          threeRow_le h1_le.1 (by omega) (Nat.zero_le 1)
        have h2' : YoungDiagram.ofPartition
            (threeRowPartition t₀ (l₁ - 1) 1 (by omega) (by omega)
              (show t₀ + (l₁ - 1) + 1 = p + q by omega)) ≤
            YoungDiagram.ofPartition (threeRowPartition l₀ (l₁ - 1) 1 (by omega) (by omega)
              (show l₀ + (l₁ - 1) + 1 = p + q + r by omega)) :=
          threeRow_le h2_le.1 le_rfl le_rfl
        have hnu_le := cliqueEigenvalue_minimalLR_move_row2_to_row3 hm₁_pos h1 h1'
        have hze0 := minimalLR_twoRow_eq_indiscrete h2 ht₁₀
        have hze' : minimalLRPartition _ _ h2' = Nat.Partition.indiscrete r := by
          rw [← threeRowPartition_zero_zero r]
          exact minimalLRPartition_threeRowPartition_eq h2' (by omega) (by omega) (by omega)
        refine ⟨_, _, minimalLRPartition _ _ h1', minimalLRPartition _ _ h2',
          by simp, isValidLRTuple_minimalLRPartition _ _ _ h1' h2', ?_⟩
        rw [xiValue_def, xiValue_def, hze0, hze', cliqueEigenvalue_indiscrete,
          cliqueEigenvalue_move_row2_to_row3 hl₁₀ hl_sum]
        have hl₁_pos' : (0 : ℤ) < l₁ := by omega
        linarith only [hl₁_pos', hnu_le]
      · -- `m₁ = 0` (`⋆'` is white since `l₁ ≤ p = m₀`, and `⋆''` is grey): move row-1 black box
        exact exists_height_three_gt_of_row1_black_fixed hr hl₁_pos h1 h2

/-- For $p \ge q \ge r > 0$, any valid Littlewood–Richardson tuple $(\lambda, \mu, \nu, \zeta)$
with $\mathrm{ht}(\lambda) < 3$ is strictly dominated in `xiValue` by a valid tuple of
height $3$. -/
theorem exists_height_three_gt_xiValue_of_height_lt {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hvalid : IsValidLRTuple lam mu nu zeta) (hht : partitionHeight lam < 3) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = 3 ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue lam mu nu zeta < xiValue lam' mu' nu' zeta' := by
  by_cases hlt2 : partitionHeight lam < 2
  · obtain ⟨lam₁, mu₁, nu₁, zeta₁, hht₁, hv₁, hxi₁⟩ :=
      exists_height_two_gt_xiValue_of_height_lt hpq hqr hr hvalid hlt2
    obtain ⟨lam', mu', nu', zeta', hht', hv', hxi'⟩ :=
      exists_height_three_gt_of_height_two hpq hqr hr hv₁ hht₁
    exact ⟨lam', mu', nu', zeta', hht', hv', hxi₁.trans hxi'⟩
  · exact exists_height_three_gt_of_height_two hpq hqr hr hvalid (by omega)

/-- For $d \in \{2, 3\}$ and $p \ge q \ge r > 0$, any valid Littlewood–Richardson tuple
$(\lambda, \mu, \nu, \zeta)$ with $\mathrm{ht}(\lambda) < d$ is strictly dominated in `xiValue` by
a valid tuple $(\lambda', \mu', \nu', \zeta')$ of full height $\mathrm{ht}(\lambda') = d$. -/
theorem exists_max_height_gt_xiValue {d p q r : ℕ}
    (hd : d ∈ ({2, 3} : Set ℕ)) (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hvalid : IsValidLRTuple lam mu nu zeta) (hht : partitionHeight lam < d) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (nu' : q.Partition)
      (zeta' : r.Partition),
      partitionHeight lam' = d ∧ IsValidLRTuple lam' mu' nu' zeta' ∧
      xiValue lam mu nu zeta < xiValue lam' mu' nu' zeta' := by
  rcases hd with rfl | h3
  · exact exists_height_two_gt_xiValue_of_height_lt hpq hqr hr hvalid hht
  · rw [Set.mem_singleton_iff] at h3; subst h3
    exact exists_height_three_gt_xiValue_of_height_lt hpq hqr hr hvalid hht

/-! ### Section 3: Optimal qubit ($d = 2$) outer partition and closed $\Xi$ formulas -/

/-- The optimal height-$2$ outer partition $\lambda \vdash p + q + r$ for the qubit ($d = 2$)
Quantum Max-Cut problem on $K_{p,q,r}$ when $p \ge q \ge r > 0$: $(p, q + r)$ if $q + r \le p$,
and the balanced two-row partition $(\lceil n / 2 \rceil, \lfloor n / 2 \rfloor)$
($n = p + q + r$) if $p < q + r$. -/
def optimalQubitPartition (p q r : ℕ) : (p + q + r).Partition :=
  if h : q + r ≤ p then
    Nat.Partition.twoRow (p + q + r) (q + r) (by omega)
  else
    Nat.Partition.twoRow (p + q + r) ((p + q + r) / 2) (by omega)

theorem optimalQubitPartition_def (p q r : ℕ) :
    optimalQubitPartition p q r =
      if h : q + r ≤ p then Nat.Partition.twoRow (p + q + r) (q + r) (by omega)
      else Nat.Partition.twoRow (p + q + r) ((p + q + r) / 2) (by omega) := (rfl)

/-- When $q + r \le p$, `optimalQubitPartition p q r` is the two-row partition $(p, q + r)$. -/
theorem optimalQubitPartition_of_ge {p q r : ℕ} (h : q + r ≤ p) :
    optimalQubitPartition p q r = Nat.Partition.twoRow (p + q + r) (q + r) (by omega) :=
  dite_eq_left h

/-- When $p < q + r$, `optimalQubitPartition p q r` is the balanced two-row partition
$(\lceil n / 2 \rceil, \lfloor n / 2 \rfloor)$ of $n = p + q + r$. -/
theorem optimalQubitPartition_of_lt {p q r : ℕ} (h : p < q + r) :
    optimalQubitPartition p q r =
      Nat.Partition.twoRow (p + q + r) ((p + q + r) / 2) (by omega) :=
  dite_eq_right (not_le.mpr h)

/-- `optimalQubitPartition p q r` always has partition height at most $2$. -/
theorem partitionHeight_optimalQubitPartition_le (p q r : ℕ) :
    partitionHeight (optimalQubitPartition p q r) ≤ 2 := by
  rw [optimalQubitPartition_def]
  split_ifs <;>
    (rw [← threeRowPartition_eq_twoRow]; exact partitionHeight_threeRowPartition_le_two _ _ _ _)

/-- When $r \le q$ and $0 < r$, `optimalQubitPartition p q r` has exact partition height $2$. -/
@[simp]
theorem partitionHeight_optimalQubitPartition {p q r : ℕ} (hqr : r ≤ q) (hr : 0 < r) :
    partitionHeight (optimalQubitPartition p q r) = 2 := by
  rw [optimalQubitPartition_def]; split_ifs with h
  · rw [← threeRowPartition_eq_twoRow, partitionHeight_threeRowPartition]
    simp [show 0 < q + r by omega]
  · rw [← threeRowPartition_eq_twoRow, partitionHeight_threeRowPartition]
    simp [show 0 < (p + q + r) / 2 by omega]

/-- For $q \le p$ and $r \le q$, `(optimalQubitPartition p q r, (p), (q), (r))` is a valid
Littlewood–Richardson tuple. -/
theorem isValidLRTuple_optimalQubitPartition {p q r : ℕ} (hpq : q ≤ p) (hqr : r ≤ q) :
    IsValidLRTuple (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
  rw [optimalQubitPartition_def]; split_ifs with h
  · rw [← threeRowPartition_eq_twoRow, ← threeRowPartition_zero_zero p]
    have h1 : YoungDiagram.ofPartition (p2 (m := p) p 0 (Nat.zero_le p) (by omega)) ≤
        YoungDiagram.ofPartition (p2 (m := p + q) p q hpq (by omega)) :=
      threeRow_le le_rfl (Nat.zero_le q) le_rfl
    have h2 : YoungDiagram.ofPartition (p2 (m := p + q) p q hpq (by omega)) ≤
        YoungDiagram.ofPartition
          (p2 (m := p + q + r) (p + q + r - (q + r)) (q + r) (by omega) (by omega)) :=
      threeRow_le (by omega) (by omega) le_rfl
    rw [← minimalLR_twoRow_eq_indiscrete h1 hpq, ← minimalLR_twoRow_eq_indiscrete h2 (by omega)]
    exact isValidLRTuple_minimalLRPartition _ _ _ h1 h2
  · rw [← threeRowPartition_eq_twoRow, ← threeRowPartition_zero_zero p]
    set n := p + q + r; set b := n / 2; set a := n - b
    have h1 : YoungDiagram.ofPartition (p2 (m := p) p 0 (Nat.zero_le p) (by omega)) ≤
        YoungDiagram.ofPartition (p2 (m := p + q) a (p + q - a) (by omega) (by omega)) :=
      threeRow_le (by omega) (Nat.zero_le _) le_rfl
    have h2 : YoungDiagram.ofPartition (p2 (m := p + q) a (p + q - a) (by omega) (by omega)) ≤
        YoungDiagram.ofPartition (p2 (m := p + q + r) a b (by omega) (by omega)) :=
      threeRow_le le_rfl (by omega) le_rfl
    rw [← minimalLR_twoRow_eq_indiscrete h1 (by omega),
      ← minimalLR_twoRow_eq_indiscrete h2 (by omega)]
    exact isValidLRTuple_minimalLRPartition _ _ _ h1 h2

/-- When $q + r \le p$, `xiValue` at `(optimalQubitPartition p q r, (p), (q), (r))` equals
$2(n - p)(p + 1)$ ($n = p + q + r$). -/
theorem xiValue_optimalQubitPartition_of_ge {p q r : ℕ} (h : q + r ≤ p) :
    xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) =
      2 * ((p + q + r : ℤ) - p) * (p + 1) := by
  rw [xiValue_indiscrete, optimalQubitPartition_of_ge h, cliqueEigenvalue_twoRow]
  have hsub : ((p + q + r - (q + r) : ℕ) : ℤ) = p := by omega
  rw [hsub]; push_cast; ring

/-- When $p < q + r$ and $p + q + r = 2k$ is even, `xiValue` at
`(optimalQubitPartition p q r, (p), (q), (r))` equals $2k(k + 1)$. -/
theorem xiValue_optimalQubitPartition_of_lt_even {p q r k : ℕ} (h : p < q + r)
    (hn : p + q + r = 2 * k) :
    xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) = 2 * (k : ℤ) * (k + 1) := by
  rw [xiValue_indiscrete, optimalQubitPartition_of_lt h, cliqueEigenvalue_twoRow]
  have hdiv : (p + q + r) / 2 = k := by omega
  have hsub : ((p + q + r - k : ℕ) : ℤ) = k := by omega
  rw [hdiv, hsub]

/-- When $p < q + r$ and $p + q + r = 2k + 1$ is odd, `xiValue` at
`(optimalQubitPartition p q r, (p), (q), (r))` equals $2k(k + 2)$. -/
theorem xiValue_optimalQubitPartition_of_lt_odd {p q r k : ℕ} (h : p < q + r)
    (hn : p + q + r = 2 * k + 1) :
    xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) = 2 * (k : ℤ) * (k + 2) := by
  rw [xiValue_indiscrete, optimalQubitPartition_of_lt h, cliqueEigenvalue_twoRow]
  have hdiv : (p + q + r) / 2 = k := by omega
  have hsub : ((p + q + r - k : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  rw [hdiv, hsub]; ring

/-! ### Section 4: Robin Hood Stages (a) and (b) and Unique $d = 2$ Maximization -/

/-- **Robin Hood Stage (a)**: for $p \ge q \ge r > 0$, any minimal height-$2$ chain
$\mu \le \tau \le \lambda$ can be transformed into a minimal height-$2$ chain
$\mu' \le \tau' \le \lambda'$ with all $r$ black boxes in row $2$ ($\tau'_1 = \lambda'_1$) such
that `xiValue` weakly increases, with equality only when $(\lambda, \mu, \nu, \zeta)$ is
unchanged. -/
theorem exists_row_two_black_chain_ge_xiValue {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {tau : (p + q).Partition}
    (hht : partitionHeight lam = 2)
    (h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau)
    (h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam) :
    ∃ (lam' : (p + q + r).Partition) (mu' : p.Partition) (tau' : (p + q).Partition)
      (h1' : YoungDiagram.ofPartition mu' ≤ YoungDiagram.ofPartition tau')
      (h2' : YoungDiagram.ofPartition tau' ≤ YoungDiagram.ofPartition lam'),
      partitionHeight lam' = 2 ∧
      (YoungDiagram.ofPartition tau').rowLen 0 = (YoungDiagram.ofPartition lam').rowLen 0 ∧
      xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) ≤
        xiValue lam' mu' (minimalLRPartition mu' tau' h1') (minimalLRPartition tau' lam' h2') ∧
      (xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) =
        xiValue lam' mu' (minimalLRPartition mu' tau' h1') (minimalLRPartition tau' lam' h2') →
        lam = lam' ∧ mu = mu' ∧
          minimalLRPartition mu tau h1 = minimalLRPartition mu' tau' h1' ∧
          minimalLRPartition tau lam h2 = minimalLRPartition tau' lam' h2') := by
  have hp : 0 < p := hr.trans_le (hqr.trans hpq)
  induction hk : (YoungDiagram.ofPartition lam).rowLen 0 -
      (YoungDiagram.ofPartition tau).rowLen 0 generalizing lam mu tau with
  | zero =>
    have hle0 := YoungDiagram.rowLen_le_of_le h2 0
    exact ⟨lam, mu, tau, h1, h2, hht, by omega, le_rfl, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  | succ k ih =>
    have hht_tau : partitionHeight tau ≤ 2 :=
      (partitionHeight_le_of_isSubpartition ((isSubpartition_iff tau lam).mpr h2)).trans hht.le
    have hht_mu : partitionHeight mu ≤ 2 :=
      (partitionHeight_le_of_isSubpartition ((isSubpartition_iff mu tau).mpr h1)).trans hht_tau
    obtain ⟨l₀, l₁, hl₁₀, hl_sum, -, -, hlam_eq⟩ := eq_threeRow_zero_of_height_le_two hht.le
    obtain ⟨t₀, t₁, ht₁₀, ht_sum, -, -, htau_eq⟩ := eq_threeRow_zero_of_height_le_two hht_tau
    obtain ⟨m₀, m₁, hm₁₀, hm_sum, -, -, hmu_eq⟩ := eq_threeRow_zero_of_height_le_two hht_mu
    subst lam tau mu
    simp only [p2, ofPartition_threeRowPartition, rowLen_threeRowDiagram_zero] at hk
    have h1_le := twoRow_le_pair h1
    have h2_le := twoRow_le_pair h2
    by_cases ht₁_pos : 0 < t₁
    · -- Stage (a)(ii): exchange rightmost non-black cell in row 2 with leftmost black cell
      -- in row 1
      have h2₁ : YoungDiagram.ofPartition (p2 (t₀ + 1) (t₁ - 1) (by omega)
          (show (t₀ + 1) + (t₁ - 1) + 0 = p + q by omega)) ≤
          YoungDiagram.ofPartition (p2 l₀ l₁ hl₁₀ hl_sum) :=
        threeRow_le (by omega) (by omega) le_rfl
      obtain ⟨hze_le, hze_eq_imp⟩ := cliqueEigenvalue_minimalLR_twoRow_le_and_eq h2 h2₁ (by omega)
      by_cases hm₁_lt : m₁ < t₁
      · have h1₁ : YoungDiagram.ofPartition (p2 m₀ m₁ hm₁₀ hm_sum) ≤
            YoungDiagram.ofPartition (p2 (t₀ + 1) (t₁ - 1) (by omega)
              (show (t₀ + 1) + (t₁ - 1) + 0 = p + q by omega)) :=
          threeRow_le (by omega) (by omega) le_rfl
        obtain ⟨hnu_le, hnu_eq_imp⟩ :=
          cliqueEigenvalue_minimalLR_twoRow_le_and_eq h1 h1₁ (by omega)
        have hxi_step : xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
            (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) ≤
            xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
              (minimalLRPartition _ _ h1₁) (minimalLRPartition _ _ h2₁) := by
          rw [xiValue_def, xiValue_def]; linarith
        obtain ⟨lam', mu', tau', h1', h2', hht', hrow', hxi_ih, heq_ih⟩ :=
          ih hht h1₁ h2₁ (by simp [p2]; omega)
        refine ⟨lam', mu', tau', h1', h2', hht', hrow', hxi_step.trans hxi_ih, fun heq_tot ↦ ?_⟩
        have hstep_eq : xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
            (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) =
            xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
              (minimalLRPartition _ _ h1₁) (minimalLRPartition _ _ h2₁) := by linarith
        rw [xiValue_def, xiValue_def] at hstep_eq
        obtain ⟨hlam_eq2, hmu_eq2, hnu_eq2, hze_eq2⟩ := heq_ih (by linarith)
        exact ⟨hlam_eq2, hmu_eq2, (hnu_eq_imp (by linarith)).trans hnu_eq2,
          (hze_eq_imp (by linarith)).trans hze_eq2⟩
      · -- Rightmost non-black cell in row 2 is white (`m₁ = t₁ > 0`): strict increase via `mu`
        have h1₁ : YoungDiagram.ofPartition (p2 (m₀ + 1) (m₁ - 1) (by omega)
            (show (m₀ + 1) + (m₁ - 1) + 0 = p by omega)) ≤
            YoungDiagram.ofPartition (p2 (t₀ + 1) (t₁ - 1) (by omega)
              (show (t₀ + 1) + (t₁ - 1) + 0 = p + q by omega)) :=
          threeRow_le (by omega) (by omega) le_rfl
        have hnu0 := minimalLR_twoRow_eq_indiscrete h1 (by omega)
        have hnu₁ := minimalLR_twoRow_eq_indiscrete h1₁ (by omega)
        have hmu_lt : cliqueEigenvalue (p2 (m₀ + 1) (m₁ - 1) (by omega)
            (show (m₀ + 1) + (m₁ - 1) + 0 = p by omega)) <
            cliqueEigenvalue (p2 m₀ m₁ hm₁₀ hm_sum) := by
          rw [p2, p2, cliqueEigenvalue_threeRowPartition_zero,
            cliqueEigenvalue_threeRowPartition_zero]
          have hm₀_s : (m₀ : ℤ) = ((p - m₁ : ℕ) : ℤ) := by omega
          have hm₀'_s : ((m₀ + 1 : ℕ) : ℤ) = ((p - (m₁ - 1) : ℕ) : ℤ) := by omega
          rw [hm₀_s, hm₀'_s]; exact two_mul_sub_strictMono (n := p) (by omega) (by omega)
        have hxi_lt : xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
            (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) <
            xiValue (p2 l₀ l₁ hl₁₀ hl_sum)
              (p2 (m := p) (m₀ + 1) (m₁ - 1) (by omega)
                (show (m₀ + 1) + (m₁ - 1) + 0 = p by omega))
              (minimalLRPartition _ _ h1₁) (minimalLRPartition _ _ h2₁) := by
          rw [xiValue_def, xiValue_def, hnu0, hnu₁, cliqueEigenvalue_indiscrete]
          linarith only [hmu_lt, hze_le]
        obtain ⟨lam', mu', tau', h1', h2', hht', hrow', hxi_ih, -⟩ :=
          ih hht h1₁ h2₁ (by simp [p2]; omega)
        exact ⟨lam', mu', tau', h1', h2', hht', hrow', (hxi_lt.trans_le hxi_ih).le,
          fun heq ↦ absurd heq (hxi_lt.trans_le hxi_ih).ne⟩
    · -- Stage (a)(i): row 2 has only black cells (`t₁ = 0`); move all row-1 black cells to row 2
      have ht₁0 : t₁ = 0 := by omega
      subst t₁
      have hm₁0 : m₁ = 0 := by omega
      subst m₁
      have hm₀p : m₀ = p := by omega
      have ht₀pq : t₀ = p + q := by omega
      subst m₀ t₀
      have h1' : YoungDiagram.ofPartition (p2 (m := p) p 0 (Nat.zero_le p) (by omega)) ≤
          YoungDiagram.ofPartition (p2 (m := p + q) (p + q) 0 (Nat.zero_le _) (by omega)) :=
        threeRow_le (by omega) le_rfl le_rfl
      have h2' : YoungDiagram.ofPartition
          (p2 (m := p + q) (p + q) 0 (Nat.zero_le _) (by omega)) ≤
          YoungDiagram.ofPartition (p2 (m := p + q + r) (p + q) r (by omega) (by omega)) :=
        threeRow_le le_rfl (Nat.zero_le r) le_rfl
      have hnu0 := minimalLR_twoRow_eq_indiscrete h1 (by omega)
      have hze0 := minimalLR_twoRow_eq_indiscrete h2 (by omega)
      have hze' := minimalLR_twoRow_eq_indiscrete h2' (by omega)
      have hmu_ind : p2 p 0 hm₁₀ hm_sum = Nat.Partition.indiscrete p :=
        threeRowPartition_zero_zero p
      have hxi_lt : xiValue (p2 l₀ l₁ hl₁₀ hl_sum) (p2 p 0 hm₁₀ hm_sum)
          (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) <
          xiValue (p2 (m := p + q + r) (p + q) r (by omega) (by omega))
            (p2 (m := p) p 0 (Nat.zero_le p) (by omega))
            (minimalLRPartition _ _ h1') (minimalLRPartition _ _ h2') := by
        rw [hnu0, hze0, hze', hmu_ind, xiValue_indiscrete, xiValue_indiscrete, p2, p2,
          cliqueEigenvalue_threeRowPartition_zero, cliqueEigenvalue_threeRowPartition_zero]
        have hl₀_s : (l₀ : ℤ) = ((p + q + r - l₁ : ℕ) : ℤ) := by omega
        have hpq_s : ((p + q : ℕ) : ℤ) = ((p + q + r - r : ℕ) : ℤ) := by omega
        rw [hl₀_s, hpq_s]
        exact two_mul_sub_strictMono (n := p + q + r) (by omega) (by omega)
      exact ⟨_, _, _, h1', h2', by simp [p2, hr], by simp [p2], hxi_lt.le,
        fun heq ↦ absurd heq hxi_lt.ne⟩

/-- **Robin Hood Stage (b)**: for $p \ge q \ge r > 0$, any minimal height-$2$ chain
$\mu \le \tau \le \lambda$ with all $r$ black boxes in row $2$ ($\tau_1 = \lambda_1$) satisfies
$\Xi \le \Xi(\lambda^*, (p), (q), (r))$ where $\lambda^*$ is `optimalQubitPartition p q r`,
with equality iff $(\lambda, \mu, \nu, \zeta) = (\lambda^*, (p), (q), (r))$. -/
theorem xiValue_row_two_black_chain_le_optimalQubitPartition {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {tau : (p + q).Partition}
    (hht : partitionHeight lam = 2)
    (h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau)
    (h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam)
    (hblack : (YoungDiagram.ofPartition tau).rowLen 0 = (YoungDiagram.ofPartition lam).rowLen 0) :
    xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) ≤
      xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ∧
    (xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) =
      xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) →
      lam = optimalQubitPartition p q r ∧ mu = Nat.Partition.indiscrete p ∧
        minimalLRPartition mu tau h1 = Nat.Partition.indiscrete q ∧
        minimalLRPartition tau lam h2 = Nat.Partition.indiscrete r) := by
  have hht_tau : partitionHeight tau ≤ 2 :=
    (partitionHeight_le_of_isSubpartition ((isSubpartition_iff tau lam).mpr h2)).trans hht.le
  obtain ⟨l₀, l₁, hl₁₀, hl_sum, hl₀_r, -, hlam_eq⟩ := eq_threeRow_zero_of_height_le_two hht.le
  obtain ⟨t₀, t₁, ht₁₀, ht_sum, ht₀_r, -, htau_eq⟩ := eq_threeRow_zero_of_height_le_two hht_tau
  rw [← hl₀_r, ← ht₀_r] at hblack
  subst lam tau l₀
  have hze0 := minimalLR_twoRow_eq_indiscrete h2 hl₁₀
  induction hk : (YoungDiagram.ofPartition mu).rowLen 1 generalizing mu with
  | zero =>
    -- Stage (b)(iii): all white boxes are in row 1 (`m₁ = 0`, so `mu = (p)`, `nu = (q)`,
    -- `zeta = (r)`)
    have hht_mu : partitionHeight mu ≤ 2 :=
      (partitionHeight_le_of_isSubpartition ((isSubpartition_iff mu _).mpr h1)).trans hht_tau
    obtain ⟨m₀, m₁, hm₁₀, hm_sum, -, hm₁_r, hmu_eq⟩ := eq_threeRow_zero_of_height_le_two hht_mu
    rw [← hm₁_r] at hk
    subst mu m₁
    have hm₀p : m₀ = p := by omega
    subst m₀
    have h1_le := (twoRow_le_pair h1).1
    have hnu0 := minimalLR_twoRow_eq_indiscrete h1 (by omega)
    have hmu_ind : p2 p 0 hm₁₀ hm_sum = Nat.Partition.indiscrete p :=
      threeRowPartition_zero_zero p
    rw [hnu0, hze0, hmu_ind, xiValue_indiscrete, xiValue_indiscrete, p2,
      cliqueEigenvalue_threeRowPartition_zero]
    have ht₀_sub : (t₀ : ℤ) = ((p + q + r - l₁ : ℕ) : ℤ) := by omega
    rw [ht₀_sub, optimalQubitPartition_def]; split_ifs with hge
    · rw [cliqueEigenvalue_twoRow]
      have hle_qr : l₁ ≤ q + r := by omega
      refine ⟨two_mul_sub_mono hle_qr (by omega), fun heq ↦ ?_⟩
      have hl₁_eq : l₁ = q + r := by
        by_contra hne
        exact (two_mul_sub_strictMono (lt_of_le_of_ne hle_qr hne) (by omega)).ne heq
      refine ⟨?_, rfl, rfl, rfl⟩
      rw [← threeRowPartition_eq_twoRow, threeRowPartition_eq_iff]; exact ⟨by omega, hl₁_eq, rfl⟩
    · rw [cliqueEigenvalue_twoRow]
      have hle_half : l₁ ≤ (p + q + r) / 2 := by omega
      refine ⟨two_mul_sub_mono hle_half (by omega), fun heq ↦ ?_⟩
      have hl₁_eq : l₁ = (p + q + r) / 2 := by
        by_contra hne
        exact (two_mul_sub_strictMono (lt_of_le_of_ne hle_half hne) (by omega)).ne heq
      refine ⟨?_, rfl, rfl, rfl⟩
      rw [← threeRowPartition_eq_twoRow, threeRowPartition_eq_iff]; exact ⟨by omega, hl₁_eq, rfl⟩
  | succ k ih =>
    have hht_mu : partitionHeight mu ≤ 2 :=
      (partitionHeight_le_of_isSubpartition ((isSubpartition_iff mu _).mpr h1)).trans hht_tau
    obtain ⟨m₀, m₁, hm₁₀, hm_sum, -, hm₁_r, hmu_eq⟩ := eq_threeRow_zero_of_height_le_two hht_mu
    rw [← hm₁_r] at hk
    subst mu
    have h1_le := twoRow_le_pair h1
    by_cases hm₀_lt : m₀ < t₀
    · -- Stage (b)(i): white cell in row 2 and grey cell in row 1; exchange strictly increases `Ξ`
      have h1' : YoungDiagram.ofPartition
          (p2 (m₀ + 1) k (by omega) (show (m₀ + 1) + k + 0 = p by omega)) ≤
          YoungDiagram.ofPartition (p2 t₀ t₁ ht₁₀ ht_sum) :=
        threeRow_le (by omega) (by omega) le_rfl
      obtain ⟨hnu_le, -⟩ := cliqueEigenvalue_minimalLR_twoRow_le_and_eq h1 h1' (by omega)
      have hmu_lt : cliqueEigenvalue
          (p2 (m₀ + 1) k (by omega) (show (m₀ + 1) + k + 0 = p by omega)) <
          cliqueEigenvalue (p2 m₀ m₁ hm₁₀ hm_sum) := by
        rw [p2, p2, cliqueEigenvalue_threeRowPartition_zero,
          cliqueEigenvalue_threeRowPartition_zero]
        have hm₀_s : (m₀ : ℤ) = ((p - m₁ : ℕ) : ℤ) := by omega
        have hm₀'_s : ((m₀ + 1 : ℕ) : ℤ) = ((p - k : ℕ) : ℤ) := by omega
        rw [hm₀_s, hm₀'_s]; exact two_mul_sub_strictMono (n := p) (by omega) (by omega)
      have hxi_lt : xiValue (p2 t₀ l₁ hl₁₀ hl_sum) (p2 m₀ m₁ hm₁₀ hm_sum)
          (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) <
          xiValue (p2 t₀ l₁ hl₁₀ hl_sum)
            (p2 (m := p) (m₀ + 1) k (by omega) (show (m₀ + 1) + k + 0 = p by omega))
            (minimalLRPartition _ _ h1') (minimalLRPartition _ _ h2) := by
        rw [xiValue_def, xiValue_def]; linarith only [hmu_lt, hnu_le]
      obtain ⟨hle_ih, -⟩ := ih h1' (by simp [p2])
      exact ⟨(hxi_lt.trans_le hle_ih).le, fun heq ↦ absurd heq (hxi_lt.trans_le hle_ih).ne⟩
    · -- Stage (b)(ii): row 1 has only white cells (`m₀ = t₀`) and row 2 has white cells
      -- (`m₁ > 0`)
      have hm₀_eq : m₀ = t₀ := by omega
      subst m₀
      have hge : q + r ≤ p := by omega
      have hnu0 := minimalLR_twoRow_eq_indiscrete h1 (by omega)
      have hxi_lt : xiValue (p2 t₀ l₁ hl₁₀ hl_sum) (p2 t₀ m₁ hm₁₀ hm_sum)
          (minimalLRPartition _ _ h1) (minimalLRPartition _ _ h2) <
          xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
            (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
        rw [hnu0, hze0, xiValue_def, cliqueEigenvalue_indiscrete, cliqueEigenvalue_indiscrete,
          cliqueEigenvalue_threeRowPartition_zero, cliqueEigenvalue_threeRowPartition_zero,
          xiValue_optimalQubitPartition_of_ge hge]
        have hl₁_eq : (l₁ : ℤ) = (m₁ : ℤ) + q + r := by omega
        have hp_eq : (p : ℤ) = (t₀ : ℤ) + m₁ := by omega
        have hqr_pos : (0 : ℤ) < (q : ℤ) + r := by omega
        have hm₁_pos : (0 : ℤ) < m₁ := by omega
        rw [hl₁_eq, hp_eq]
        have hdiff :
            2 * ((t₀ : ℤ) + m₁ + q + r - (t₀ + m₁)) * (t₀ + m₁ + 1) -
              (2 * ((m₁ : ℤ) + q + r) * (t₀ + 1) - 2 * (m₁ : ℤ) * (t₀ + 1)) =
            2 * ((q : ℤ) + r) * m₁ := by ring
        have hpos : (0 : ℤ) < 2 * ((q : ℤ) + r) * m₁ := by positivity
        linarith only [hdiff, hpos]
      exact ⟨hxi_lt.le, fun heq ↦ absurd heq hxi_lt.ne⟩

private theorem xiValue_le_and_eq_optimalQubitPartition {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hht : partitionHeight lam ≤ 2) (hvalid : IsValidLRTuple lam mu nu zeta) :
    xiValue lam mu nu zeta ≤
      xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ∧
    (xiValue lam mu nu zeta =
      xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) →
      lam = optimalQubitPartition p q r ∧ mu = Nat.Partition.indiscrete p ∧
        nu = Nat.Partition.indiscrete q ∧ zeta = Nat.Partition.indiscrete r) := by
  have hopt_pos : 0 < xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
      (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) := by
    rw [xiValue_indiscrete, optimalQubitPartition_def]
    split_ifs with hge <;>
      { rw [cliqueEigenvalue_twoRow]
        exact mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega))) (by omega) }
  by_cases hlt2 : partitionHeight lam < 2
  · obtain ⟨-, -, -, -, hxi0⟩ := minimalLR_height_one_chain_eq_indiscrete hvalid (by omega)
    rw [hxi0]; exact ⟨hopt_pos.le, fun heq ↦ absurd heq hopt_pos.ne⟩
  · have hht2 : partitionHeight lam = 2 := by omega
    obtain ⟨tau, ⟨T₁⟩, ⟨T₂⟩⟩ := (isValidLRTuple_iff_exists lam mu nu zeta).mp hvalid
    have h1 : YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition tau := T₁.1.le
    have h2 : YoungDiagram.ofPartition tau ≤ YoungDiagram.ofPartition lam := T₂.1.le
    have hnu_le := cliqueEigenvalue_minimalLRPartition_le h1 ⟨T₁⟩
    have hze_le := cliqueEigenvalue_minimalLRPartition_le h2 ⟨T₂⟩
    have hxi_min : xiValue lam mu nu zeta ≤
        xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) := by
      rw [xiValue_def, xiValue_def]; linarith
    obtain ⟨lam', mu', tau', h1', h2', hht', hblack', hxi_a, heq_a⟩ :=
      exists_row_two_black_chain_ge_xiValue hpq hqr hr hht2 h1 h2
    obtain ⟨hxi_b, heq_b⟩ :=
      xiValue_row_two_black_chain_le_optimalQubitPartition hpq hqr hr hht' h1' h2' hblack'
    refine ⟨hxi_min.trans (hxi_a.trans hxi_b), fun heq_tot ↦ ?_⟩
    obtain ⟨hlam'_opt, hmu'_opt, hnu'_opt, hze'_opt⟩ := heq_b (by linarith)
    obtain ⟨hlam_eq, hmu_eq, hnu0_eq, hze0_eq⟩ := heq_a (by linarith)
    have hnu0_opt := hnu0_eq.trans hnu'_opt
    have hze0_opt := hze0_eq.trans hze'_opt
    have hxi_eq_min : xiValue lam mu nu zeta =
        xiValue lam mu (minimalLRPartition mu tau h1) (minimalLRPartition tau lam h2) := by
      linarith
    rw [xiValue_def, xiValue_def, hnu0_opt, hze0_opt, cliqueEigenvalue_indiscrete,
      cliqueEigenvalue_indiscrete] at hxi_eq_min
    have hnu_nonneg := cliqueEigenvalue_nonneg nu
    have hze_nonneg := cliqueEigenvalue_nonneg zeta
    obtain ⟨-, hnu_sub, hze_sub⟩ := subpartitions_of_isValidLRTuple hvalid
    have hnu_eq : nu = Nat.Partition.indiscrete q :=
      eq_indiscrete_of_height_le_two_of_cliqueEigenvalue_eq_zero
        ((partitionHeight_le_of_isSubpartition hnu_sub).trans hht) (by linarith)
    have hze_eq : zeta = Nat.Partition.indiscrete r :=
      eq_indiscrete_of_height_le_two_of_cliqueEigenvalue_eq_zero
        ((partitionHeight_le_of_isSubpartition hze_sub).trans hht) (by linarith)
    exact ⟨hlam_eq.trans hlam'_opt, hmu_eq.trans hmu'_opt, hnu_eq, hze_eq⟩

/-- For $p \ge q \ge r > 0$, `optimalQubitPartition p q r` paired with single-row block partitions
$((p), (q), (r))$ maximizes `xiValue` over all valid Littlewood–Richardson tuples
$(\lambda, \mu, \nu, \zeta)$ with $\mathrm{ht}(\lambda) \le 2$. -/
theorem xiValue_le_optimalQubitPartition {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hht : partitionHeight lam ≤ 2) (hvalid : IsValidLRTuple lam mu nu zeta) :
    xiValue lam mu nu zeta ≤
      xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
        (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) :=
  (xiValue_le_and_eq_optimalQubitPartition hpq hqr hr hht hvalid).1

/-- For $p \ge q \ge r > 0$ and any valid Littlewood–Richardson tuple $(\lambda, \mu, \nu, \zeta)$
with $\mathrm{ht}(\lambda) \le 2$, `xiValue` attains the maximum value
`xiValue (optimalQubitPartition p q r) (indiscrete p) (indiscrete q) (indiscrete r)` if and
only if $(\lambda, \mu, \nu, \zeta) =
(\mathrm{optimalQubitPartition}\; p\; q\; r, (p), (q), (r))$. -/
theorem xiValue_eq_optimalQubitPartition_iff {p q r : ℕ}
    (hpq : q ≤ p) (hqr : r ≤ q) (hr : 0 < r)
    {lam : (p + q + r).Partition} {mu : p.Partition} {nu : q.Partition} {zeta : r.Partition}
    (hht : partitionHeight lam ≤ 2) (hvalid : IsValidLRTuple lam mu nu zeta) :
    xiValue lam mu nu zeta =
        xiValue (optimalQubitPartition p q r) (Nat.Partition.indiscrete p)
          (Nat.Partition.indiscrete q) (Nat.Partition.indiscrete r) ↔
      lam = optimalQubitPartition p q r ∧ mu = Nat.Partition.indiscrete p ∧
        nu = Nat.Partition.indiscrete q ∧ zeta = Nat.Partition.indiscrete r :=
  ⟨(xiValue_le_and_eq_optimalQubitPartition hpq hqr hr hht hvalid).2,
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

end Papers.arxiv_2512_03740
