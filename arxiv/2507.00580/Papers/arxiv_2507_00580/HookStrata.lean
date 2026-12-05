module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2507_00580.Defs

/-!
# Representation-Indexing Hook Strata and Balanced Base-$p$ Bijection

This module formalizes the hook-partition indexing sets $V^r_0, V^r_s, W^r_0, W^r_s$, the
level-indexed sets $\Lambda_1(r), \Lambda_2(r)$ and all-level unions $\Lambda_1, \Lambda_2,
\Lambda$, their exact cardinalities, pairwise disjointness at fixed $r$, Burnside
sum-of-squares identities matching $|G_r|$ and $|SG_r|$, and the balanced base-$p$ bijection
$k' \leftrightarrow l$ of Remark 1 verified on Example 3.7.

## Main declarations

- `Papers.arxiv_2507_00580.stratumV0`, `Papers.arxiv_2507_00580.stratumVs`,
  `Papers.arxiv_2507_00580.stratumW0`, `Papers.arxiv_2507_00580.stratumWs`:
  hook-partition strata indexing irreducible representations of $G_r$ and $SG_r$.
- `Papers.arxiv_2507_00580.lambda1Level`, `Papers.arxiv_2507_00580.lambda2Level`,
  `Papers.arxiv_2507_00580.lambda1Set`, `Papers.arxiv_2507_00580.lambda2Set`,
  `Papers.arxiv_2507_00580.lambdaSet`: level-indexed finite sets and all-$r$ unions.
- `Papers.arxiv_2507_00580.sum_sq_irrepDimGr`, `Papers.arxiv_2507_00580.sum_sq_irrepDimSGr`:
  $\sum_{\lambda \in \Lambda_1(r)} (\dim \lambda)^2 = |G_r|$ and
  $\sum_{\lambda \in \Lambda_2(r)} (\dim \lambda)^2 = |SG_r|$.
- `Papers.arxiv_2507_00580.digitNu`, `Papers.arxiv_2507_00580.legOffsetToIdempotentEquiv`,
  `Papers.arxiv_2507_00580.example_3_7_idempotentIndices`: Remark 1 balanced base-$p$
  bijection $k' \leftrightarrow l$ and concrete verification of all 9 pairs in Example 3.7.

## Source correspondence

- `Paper2rsl.tex`, lines 88–97: definitions of $V^r_0, V^r_s, W^r_0, W^r_s$ and degrees.
- `Paper2rsl.tex`, lines 183–218 (Remark 1 `\label{rem1}`): `digitNu`, `nuBaseSum`,
  `legOffsetToIdempotentEquiv`.
- `Paper2rsl.tex`, lines 409–412 (Notation $\Lambda_1, \Lambda_2, \Lambda$): `lambda1Level`,
  `lambda2Level`, `lambda1Set`, `lambda2Set`, `lambdaSet`.
- `Paper2rsl.tex`, lines 572–614 (Example 3.7): `example_3_7_idempotentIndices`.
-/

public section

namespace Papers.arxiv_2507_00580

/-- Scoped decidable equality on `YoungDiagram` via cell `Finset` extensionality. -/
scoped instance instDecidableEqYoungDiagram : DecidableEq YoungDiagram :=
  fun a b ↦ decidable_of_iff (a.cells = b.cells) YoungDiagram.ext_iff.symm

/-! ### Part 1: Hook Stratum Sizes and Leg Bounds -/

/-- Box count $p^{r - 1}(p - 1)$ of hook partitions in $V^r_0$ and $W^r_0$. -/
def sizeV0 (p r : ℕ) : ℕ :=
  unitOrder p r

theorem sizeV0_def (p r : ℕ) : sizeV0 p r = unitOrder p r := by rfl

/-- Box count $p^{r - s}[2sp - (2s + 1)]$ of hook partitions in $V^r_s$ ($1 \le s \le r$). -/
def sizeVs (p r s : ℕ) : ℕ :=
  p ^ (r - s) * (2 * s * p - (2 * s + 1))

theorem sizeVs_def (p r s : ℕ) :
    sizeVs p r s = p ^ (r - s) * (2 * s * p - (2 * s + 1)) := by rfl

/-- Minimum leg length $p^{r - s}[sp - (s + 1)]$ for $V^r_s$. -/
def legMinVs (p r s : ℕ) : ℕ :=
  p ^ (r - s) * (s * p - (s + 1))

theorem legMinVs_def (p r s : ℕ) :
    legMinVs p r s = p ^ (r - s) * (s * p - (s + 1)) := by rfl

/-- Exclusive upper leg bound $s p^{r - s}(p - 1)$ for $V^r_s$. -/
def legMaxVs (p r s : ℕ) : ℕ :=
  s * p ^ (r - s) * (p - 1)

theorem legMaxVs_def (p r s : ℕ) :
    legMaxVs p r s = s * p ^ (r - s) * (p - 1) := by rfl

/-- Box count $p^{r - s - 1}[(2s + 1)p - 2(s + 1)]$ of hook partitions in $W^r_s$
($1 \le s \le r - 1$). -/
def sizeWs (p r s : ℕ) : ℕ :=
  p ^ (r - s - 1) * ((2 * s + 1) * p - 2 * (s + 1))

theorem sizeWs_def (p r s : ℕ) :
    sizeWs p r s = p ^ (r - s - 1) * ((2 * s + 1) * p - 2 * (s + 1)) := by rfl

/-- Minimum leg length $p^{r - s - 1}[sp - (s + 1)]$ for $W^r_s$. -/
def legMinWs (p r s : ℕ) : ℕ :=
  p ^ (r - s - 1) * (s * p - (s + 1))

theorem legMinWs_def (p r s : ℕ) :
    legMinWs p r s = p ^ (r - s - 1) * (s * p - (s + 1)) := by rfl

/-- Exclusive upper leg bound $(s + 1) p^{r - s - 1}(p - 1)$ for $W^r_s$. -/
def legMaxWs (p r s : ℕ) : ℕ :=
  (s + 1) * p ^ (r - s - 1) * (p - 1)

theorem legMaxWs_def (p r s : ℕ) :
    legMaxWs p r s = (s + 1) * p ^ (r - s - 1) * (p - 1) := by rfl

/-- Exact width `legMinVs p r s + p ^ (r - s) = legMaxVs p r s` for $p \ge 3$ and $s \ge 1$. -/
theorem legMinVs_add_pow_eq_legMaxVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    legMinVs p r s + p ^ (r - s) = legMaxVs p r s := by
  rw [legMinVs_def, legMaxVs_def]
  have h1 : s + 1 ≤ s * p := by nlinarith
  have hp1 : 1 ≤ p := by omega
  have h2 : (s * p - (s + 1)) + 1 = s * (p - 1) := by
    zify [h1, hp1]
    ring
  calc
    p ^ (r - s) * (s * p - (s + 1)) + p ^ (r - s)
      = p ^ (r - s) * ((s * p - (s + 1)) + 1) := by ring
    _ = p ^ (r - s) * (s * (p - 1)) := by rw [h2]
    _ = s * p ^ (r - s) * (p - 1) := by ring

/-- Every leg index in $V^r_s$ is strictly smaller than `sizeVs p r s`. -/
theorem legMaxVs_le_sizeVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    legMaxVs p r s ≤ sizeVs p r s := by
  rw [legMaxVs_def, sizeVs_def]
  have hle : s * (p - 1) ≤ 2 * s * p - (2 * s + 1) := by
    have h1 : 2 * s + 1 ≤ 2 * s * p := by nlinarith
    have h2 : 1 ≤ p := by omega
    zify [h1, h2]
    nlinarith
  calc
    s * p ^ (r - s) * (p - 1) = p ^ (r - s) * (s * (p - 1)) := by ring
    _ ≤ p ^ (r - s) * (2 * s * p - (2 * s + 1)) := Nat.mul_le_mul_left _ hle

/-- Exact width `legMinWs p r s + p ^ (r - s) = legMaxWs p r s` for $p \ge 3$, $s \ge 1$, and
$s + 1 \le r$. -/
theorem legMinWs_add_pow_eq_legMaxWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) :
    legMinWs p r s + p ^ (r - s) = legMaxWs p r s := by
  rw [legMinWs_def, legMaxWs_def]
  have hpow : p ^ (r - s) = p ^ (r - s - 1) * p := by
    have hexp : r - s = (r - s - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
  have h1 : s + 1 ≤ s * p := by nlinarith
  have h2 : (s * p - (s + 1)) + p = (s + 1) * (p - 1) := by
    have hp1 : 1 ≤ p := by omega
    zify [h1, hp1]
    ring
  calc
    p ^ (r - s - 1) * (s * p - (s + 1)) + p ^ (r - s)
      = p ^ (r - s - 1) * ((s * p - (s + 1)) + p) := by rw [hpow]; ring
    _ = p ^ (r - s - 1) * ((s + 1) * (p - 1)) := by rw [h2]
    _ = (s + 1) * p ^ (r - s - 1) * (p - 1) := by ring

/-- Every leg index in $W^r_s$ is strictly smaller than `sizeWs p r s`. -/
theorem legMaxWs_le_sizeWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    legMaxWs p r s ≤ sizeWs p r s := by
  rw [legMaxWs_def, sizeWs_def]
  have hle : (s + 1) * (p - 1) ≤ (2 * s + 1) * p - 2 * (s + 1) := by
    have h1 : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
    have h2 : 1 ≤ p := by omega
    zify [h1, h2]
    nlinarith
  calc
    (s + 1) * p ^ (r - s - 1) * (p - 1) = p ^ (r - s - 1) * ((s + 1) * (p - 1)) := by ring
    _ ≤ p ^ (r - s - 1) * ((2 * s + 1) * p - 2 * (s + 1)) := Nat.mul_le_mul_left _ hle

/-! ### Part 2: Parity and Strict Monotonicity of Stratum Box Counts -/

/-- For odd $p$, `sizeV0 p r` is even. -/
theorem even_sizeV0 {p r : ℕ} (hodd : Odd p) : Even (sizeV0 p r) := by
  rw [sizeV0_def, unitOrder_def]
  rcases hodd with ⟨k, hk⟩
  refine ⟨p ^ (r - 1) * k, ?_⟩
  rw [hk]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub]
  ring

/-- For odd $p \ge 3$ and $s \ge 1$, `sizeVs p r s` is odd. -/
theorem odd_sizeVs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s) :
    Odd (sizeVs p r s) := by
  rw [sizeVs_def]
  apply Odd.mul (Odd.pow hodd)
  have hle : 2 * s + 1 ≤ 2 * s * p := by nlinarith
  rcases hodd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hsub : s + 1 ≤ 2 * s * k + s := by nlinarith
  refine ⟨2 * s * k + s - (s + 1), ?_⟩
  subst hk
  zify [hle, hsub]
  ring

/-- For odd $p \ge 3$ and $s \ge 1$, `sizeWs p r s` is odd. -/
theorem odd_sizeWs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s) :
    Odd (sizeWs p r s) := by
  rw [sizeWs_def]
  apply Odd.mul (Odd.pow hodd)
  have hle : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
  rcases hodd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hsub : 1 ≤ (2 * s + 1) * k := by nlinarith
  refine ⟨(2 * s + 1) * k - 1, ?_⟩
  subst hk
  zify [hle, hsub]
  ring

/-- At fixed $r$, `sizeVs p r s` is strictly decreasing in $s$ on $1 \le s \le r$. -/
theorem sizeVs_strictAntiOn {p r s₁ s₂ : ℕ} (hp : 3 ≤ p) (hs₁ : 1 ≤ s₁)
    (hlt : s₁ < s₂) (hs₂ : s₂ ≤ r) :
    sizeVs p r s₂ < sizeVs p r s₁ := by
  have hp_pos : 0 < p := by omega
  have hstep : ∀ s, 1 ≤ s → s + 1 ≤ r → sizeVs p r (s + 1) < sizeVs p r s := by
    intro s hs hsr
    rw [sizeVs_def, sizeVs_def]
    have hpow : p ^ (r - s) = p ^ (r - (s + 1)) * p := by
      have hexp : r - s = (r - (s + 1)) + 1 := by omega
      rw [hexp, pow_succ]
    rw [hpow, mul_assoc (p ^ (r - (s + 1)))]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos hp_pos _)
    have h1 : 2 * s + 1 ≤ 2 * s * p := by nlinarith
    have h2 : 2 * (s + 1) + 1 ≤ 2 * (s + 1) * p := by nlinarith
    zify [h1, h2]
    have hdiff : (p : ℤ) * (2 * s * p - (2 * s + 1)) -
        (2 * (s + 1) * p - (2 * (s + 1) + 1)) =
        (p - 1) * (2 * s * (p - 1) - 3) := by ring
    have hpos1 : (2 : ℤ) ≤ p - 1 := by omega
    have hpos2 : (1 : ℤ) ≤ 2 * s * (p - 1) - 3 := by nlinarith
    nlinarith
  obtain ⟨d, _, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  clear hlt
  induction d with
  | zero => simpa using hstep s₁ hs₁ hs₂
  | succ d ih =>
      have hmid : s₁ + (d + 1) ≤ r := by omega
      exact (hstep (s₁ + d + 1) (by omega) hs₂).trans (ih hmid)

/-- At fixed $r$, `sizeWs p r s` is strictly decreasing in $s$ on $1 \le s \le r - 1$. -/
theorem sizeWs_strictAntiOn {p r s₁ s₂ : ℕ} (hp : 3 ≤ p) (hs₁ : 1 ≤ s₁)
    (hlt : s₁ < s₂) (hs₂ : s₂ + 1 ≤ r) :
    sizeWs p r s₂ < sizeWs p r s₁ := by
  have hp_pos : 0 < p := by omega
  have hstep : ∀ s, 1 ≤ s → s + 2 ≤ r → sizeWs p r (s + 1) < sizeWs p r s := by
    intro s hs hsr
    rw [sizeWs_def, sizeWs_def]
    have hpow : p ^ (r - s - 1) = p ^ (r - (s + 1) - 1) * p := by
      have hexp : r - s - 1 = (r - (s + 1) - 1) + 1 := by omega
      rw [hexp, pow_succ]
    rw [hpow, mul_assoc (p ^ (r - (s + 1) - 1))]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos hp_pos _)
    have h1 : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
    have h2 : 2 * (s + 2) ≤ (2 * (s + 1) + 1) * p := by nlinarith
    zify [h1, h2]
    have hdiff : (p : ℤ) * ((2 * s + 1) * p - 2 * (s + 1)) -
        ((2 * (s + 1) + 1) * p - 2 * (s + 2)) =
        (p - 1) * ((2 * s + 1) * (p - 1) - 3) := by ring
    have hpos1 : (2 : ℤ) ≤ p - 1 := by omega
    have hpos2 : (3 : ℤ) ≤ (2 * s + 1) * (p - 1) - 3 := by nlinarith
    nlinarith
  obtain ⟨d, _, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  clear hlt
  induction d with
  | zero => simpa using hstep s₁ hs₁ hs₂
  | succ d ih =>
      have hmid : s₁ + (d + 1) + 1 ≤ r := by omega
      exact (hstep (s₁ + d + 1) (by omega) hs₂).trans (ih hmid)

/-! ### Part 3: Finite Hook Strata $V^r_0, V^r_s, W^r_0, W^r_s$ and Unions $\Lambda_1, \Lambda_2$ -/

/-- Stratum $V^r_0 = \{\lambda(p^{r - 1}(p - 1), i) \mid 0 \le i < p^{r - 1}(p - 1)\}$ indexing
the $1$-dimensional irreducible representations of $G_r$. -/
def stratumV0 (p r : ℕ) : Finset YoungDiagram :=
  (Finset.range (sizeV0 p r)).image (hookDiagram (sizeV0 p r))

/-- Stratum $V^r_s$ ($1 \le s \le r$) indexing the $p^{s - 1}(p - 1)$-dimensional irreducible
representations of $G_r$. -/
def stratumVs (p r s : ℕ) : Finset YoungDiagram :=
  (Finset.Ico (legMinVs p r s) (legMaxVs p r s)).image (hookDiagram (sizeVs p r s))

/-- Stratum $W^r_0 = \{\lambda(p^{r - 1}(p - 1), i) \mid 0 \le i < p^{r - 1}(p - 1)\}$ indexing
the $1$-dimensional irreducible representations of $SG_r$. -/
def stratumW0 (p r : ℕ) : Finset YoungDiagram :=
  stratumV0 p r

@[simp]
theorem stratumW0_eq_stratumV0 (p r : ℕ) : stratumW0 p r = stratumV0 p r := by rfl

/-- Stratum $W^r_s$ ($1 \le s \le r - 1$) indexing the $p^{s - 1}(p - 1)$-dimensional irreducible
representations of $SG_r$. -/
def stratumWs (p r s : ℕ) : Finset YoungDiagram :=
  (Finset.Ico (legMinWs p r s) (legMaxWs p r s)).image (hookDiagram (sizeWs p r s))

/-- Complete indexing `Finset` $\Lambda_1(r) = V^r_0 \cup \bigcup_{s = 1}^r V^r_s$ for $G_r$ at
fixed level $r$. -/
def lambda1Level (p r : ℕ) : Finset YoungDiagram :=
  stratumV0 p r ∪ (Finset.Icc 1 r).biUnion (stratumVs p r)

/-- Complete indexing `Finset` $\Lambda_2(r) = W^r_0 \cup \bigcup_{s = 1}^{r - 1} W^r_s$ for
$SG_r$ at fixed level $r$. -/
def lambda2Level (p r : ℕ) : Finset YoungDiagram :=
  stratumW0 p r ∪ (Finset.Icc 1 (r - 1)).biUnion (stratumWs p r)

/-- All-level union $\Lambda_1 = \bigcup_{r \ge 1} \Lambda_1(r)$ (`Paper2rsl.tex`, line 410). -/
def lambda1Set (p : ℕ) : Set YoungDiagram :=
  ⋃ (r : ℕ) (_ : 1 ≤ r), (lambda1Level p r : Set YoungDiagram)

/-- All-level union $\Lambda_2 = \bigcup_{r \ge 1} \Lambda_2(r)$ (`Paper2rsl.tex`, line 410). -/
def lambda2Set (p : ℕ) : Set YoungDiagram :=
  ⋃ (r : ℕ) (_ : 1 ≤ r), (lambda2Level p r : Set YoungDiagram)

/-- Total hook-partition universe $\Lambda = \Lambda_1 \cup \Lambda_2$
(`Paper2rsl.tex`, line 411). -/
def lambdaSet (p : ℕ) : Set YoungDiagram :=
  lambda1Set p ∪ lambda2Set p

theorem mem_stratumV0_iff {p r : ℕ} {μ : YoungDiagram} :
    μ ∈ stratumV0 p r ↔ ∃ i < sizeV0 p r, hookDiagram (sizeV0 p r) i = μ := by
  simp [stratumV0]

theorem mem_stratumVs_iff {p r s : ℕ} {μ : YoungDiagram} :
    μ ∈ stratumVs p r s ↔
      ∃ i, (legMinVs p r s ≤ i ∧ i < legMaxVs p r s) ∧ hookDiagram (sizeVs p r s) i = μ := by
  simp [stratumVs]

theorem mem_stratumWs_iff {p r s : ℕ} {μ : YoungDiagram} :
    μ ∈ stratumWs p r s ↔
      ∃ i, (legMinWs p r s ≤ i ∧ i < legMaxWs p r s) ∧ hookDiagram (sizeWs p r s) i = μ := by
  simp [stratumWs]

theorem card_eq_sizeV0_of_mem_stratumV0 {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) :
    μ.card = sizeV0 p r := by
  rcases mem_stratumV0_iff.mp hμ with ⟨i, _, rfl⟩
  exact card_hookDiagram _ _

theorem card_eq_sizeVs_of_mem_stratumVs {p r s : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ stratumVs p r s) :
    μ.card = sizeVs p r s := by
  rcases mem_stratumVs_iff.mp hμ with ⟨i, _, rfl⟩
  exact card_hookDiagram _ _

theorem card_eq_sizeWs_of_mem_stratumWs {p r s : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ stratumWs p r s) :
    μ.card = sizeWs p r s := by
  rcases mem_stratumWs_iff.mp hμ with ⟨i, _, rfl⟩
  exact card_hookDiagram _ _

/-- Exact cardinality $|V^r_0| = p^{r - 1}(p - 1)$. -/
@[simp]
theorem card_stratumV0 (p r : ℕ) : (stratumV0 p r).card = unitOrder p r := by
  rw [stratumV0, Finset.card_image_of_injOn, Finset.card_range, sizeV0_def]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  exact ((hookDiagram_eq_iff hi hj).mp hij).2

/-- Exact cardinality $|W^r_0| = p^{r - 1}(p - 1)$. -/
theorem card_stratumW0 (p r : ℕ) : (stratumW0 p r).card = unitOrder p r :=
  card_stratumV0 p r

/-- Exact cardinality $|V^r_s| = p^{r - s}$ for $p \ge 3$ and $1 \le s$. -/
theorem card_stratumVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    (stratumVs p r s).card = p ^ (r - s) := by
  have hle : legMaxVs p r s ≤ sizeVs p r s := legMaxVs_le_sizeVs hp hs
  rw [stratumVs, Finset.card_image_of_injOn, Nat.card_Ico]
  · have hwidth := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
    omega
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    exact ((hookDiagram_eq_iff (lt_of_lt_of_le hi.2 hle) (lt_of_lt_of_le hj.2 hle)).mp hij).2

/-- Exact cardinality $|W^r_s| = p^{r - s}$ for $p \ge 3$, $1 \le s$, and $s + 1 \le r$. -/
theorem card_stratumWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) :
    (stratumWs p r s).card = p ^ (r - s) := by
  have hle : legMaxWs p r s ≤ sizeWs p r s := legMaxWs_le_sizeWs hp hs
  rw [stratumWs, Finset.card_image_of_injOn, Nat.card_Ico]
  · have hwidth := legMinWs_add_pow_eq_legMaxWs hp hs hsr
    omega
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    exact ((hookDiagram_eq_iff (lt_of_lt_of_le hi.2 hle) (lt_of_lt_of_le hj.2 hle)).mp hij).2

/-- At fixed $r$, $V^r_0$ is disjoint from $V^r_s$ for every $s \ge 1$ when $p \ge 3$ is odd. -/
theorem disjoint_stratumV0_stratumVs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s) :
    Disjoint (stratumV0 p r) (stratumVs p r s) := by
  rw [Finset.disjoint_left]
  intro μ h0 hs'
  have hcard0 := card_eq_sizeV0_of_mem_stratumV0 h0
  have hcards := card_eq_sizeVs_of_mem_stratumVs hs'
  have hev : Even μ.card := hcard0 ▸ even_sizeV0 hodd
  have hod : Odd μ.card := hcards ▸ odd_sizeVs hodd hp hs
  exact (Nat.not_odd_iff_even.mpr hev) hod

/-- At fixed $r$, $W^r_0$ is disjoint from $W^r_s$ for every $s \ge 1$ when $p \ge 3$ is odd. -/
theorem disjoint_stratumW0_stratumWs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s) :
    Disjoint (stratumW0 p r) (stratumWs p r s) := by
  rw [Finset.disjoint_left]
  intro μ h0 hs'
  have hcard0 := card_eq_sizeV0_of_mem_stratumV0 h0
  have hcards := card_eq_sizeWs_of_mem_stratumWs hs'
  have hev : Even μ.card := hcard0 ▸ even_sizeV0 hodd
  have hod : Odd μ.card := hcards ▸ odd_sizeWs hodd hp hs
  exact (Nat.not_odd_iff_even.mpr hev) hod

/-- At fixed $r$, the strata $V^r_s$ ($1 \le s \le r$) are pairwise disjoint. -/
theorem pairwiseDisjoint_stratumVs {p r : ℕ} (hp : 3 ≤ p) :
    (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint (stratumVs p r) := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
  change Disjoint (stratumVs p r s₁) (stratumVs p r s₂)
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  have hc₁ := card_eq_sizeVs_of_mem_stratumVs h₁
  have hc₂ := card_eq_sizeVs_of_mem_stratumVs h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_gt (sizeVs_strictAntiOn hp hs₁.1 hlt hs₂.2)) (hc₁.symm.trans hc₂)
  · exact (ne_of_lt (sizeVs_strictAntiOn hp hs₂.1 hgt hs₁.2)) (hc₁.symm.trans hc₂)

/-- At fixed $r$, the strata $W^r_s$ ($1 \le s \le r - 1$) are pairwise disjoint. -/
theorem pairwiseDisjoint_stratumWs {p r : ℕ} (hp : 3 ≤ p) :
    (Finset.Icc 1 (r - 1) : Set ℕ).PairwiseDisjoint (stratumWs p r) := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
  change Disjoint (stratumWs p r s₁) (stratumWs p r s₂)
  rw [Finset.disjoint_left]
  intro μ h₁ h₂
  have hc₁ := card_eq_sizeWs_of_mem_stratumWs h₁
  have hc₂ := card_eq_sizeWs_of_mem_stratumWs h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_gt (sizeWs_strictAntiOn hp hs₁.1 hlt (by omega))) (hc₁.symm.trans hc₂)
  · exact (ne_of_lt (sizeWs_strictAntiOn hp hs₂.1 hgt (by omega))) (hc₁.symm.trans hc₂)

/-- The all-level set $\Lambda_1$ is infinite for every $p \ge 3$. -/
theorem infinite_lambda1Set {p : ℕ} (hp : 3 ≤ p) : (lambda1Set p).Infinite := by
  have hinj : Function.Injective (fun r : ℕ ↦ hookDiagram (sizeV0 p (r + 1)) 0) := by
    intro r₁ r₂ h
    have hc : sizeV0 p (r₁ + 1) = sizeV0 p (r₂ + 1) := by
      have := congrArg YoungDiagram.card h
      simpa using this
    simp only [sizeV0_def, unitOrder_def, add_tsub_cancel_right] at hc
    have hpow : p ^ r₁ = p ^ r₂ := Nat.eq_of_mul_eq_mul_right (by omega) hc
    exact (Nat.pow_right_injective (by omega)) hpow
  refine Set.infinite_of_injective_forall_mem hinj (fun r ↦ ?_)
  rw [lambda1Set]
  refine Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
  rw [Finset.mem_coe, lambda1Level, Finset.mem_union]
  left
  rw [mem_stratumV0_iff]
  refine ⟨0, ?_, rfl⟩
  rw [sizeV0_def, unitOrder_def]
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)

/-- The all-level set $\Lambda_2$ is infinite for every $p \ge 3$. -/
theorem infinite_lambda2Set {p : ℕ} (hp : 3 ≤ p) : (lambda2Set p).Infinite := by
  have hinj : Function.Injective (fun r : ℕ ↦ hookDiagram (sizeV0 p (r + 1)) 0) := by
    intro r₁ r₂ h
    have hc : sizeV0 p (r₁ + 1) = sizeV0 p (r₂ + 1) := by
      have := congrArg YoungDiagram.card h
      simpa using this
    simp only [sizeV0_def, unitOrder_def, add_tsub_cancel_right] at hc
    have hpow : p ^ r₁ = p ^ r₂ := Nat.eq_of_mul_eq_mul_right (by omega) hc
    exact (Nat.pow_right_injective (by omega)) hpow
  refine Set.infinite_of_injective_forall_mem hinj (fun r ↦ ?_)
  rw [lambda2Set]
  refine Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
  rw [Finset.mem_coe, lambda2Level, Finset.mem_union]
  left
  rw [stratumW0_eq_stratumV0, mem_stratumV0_iff]
  refine ⟨0, ?_, rfl⟩
  rw [sizeV0_def, unitOrder_def]
  exact Nat.mul_pos (pow_pos (by omega) _) (by omega)

/-- Cross-level overlap phenomenon: for $p = 3$, $\lambda(15, 7)$ belongs simultaneously to
$W^3_1$ and $V^4_4$. -/
theorem crossLevel_overlap_hookDiagram_15_7 :
    hookDiagram 15 7 ∈ stratumWs 3 3 1 ∧ hookDiagram 15 7 ∈ stratumVs 3 4 4 := by
  constructor
  · rw [mem_stratumWs_iff]
    exact ⟨7, ⟨by decide, by decide⟩, rfl⟩
  · rw [mem_stratumVs_iff]
    exact ⟨7, ⟨by decide, by decide⟩, rfl⟩

/-! ### Part 4: Representation Dimensions and Sum-of-Squares Identities -/

/-- Dimension $p^{s - 1}(p - 1)$ of a $p$-stratum at parameter $s \ge 1$ ($1$ when $s = 0$). -/
def stratumDim (p s : ℕ) : ℕ :=
  if s = 0 then 1 else p ^ (s - 1) * (p - 1)

@[simp]
theorem stratumDim_zero (p : ℕ) : stratumDim p 0 = 1 := by rfl

theorem stratumDim_of_pos (p : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    stratumDim p s = p ^ (s - 1) * (p - 1) := by
  have hs0 : s ≠ 0 := by omega
  simp [stratumDim, hs0]

/-- Irreducible representation degree assigned to $\mu \in \Lambda_1(r)$ at level $r$. -/
def irrepDimGr (p r : ℕ) (μ : YoungDiagram) : ℕ :=
  if μ ∈ stratumV0 p r then 1
  else ((Finset.Icc 1 r).filter (fun s ↦ μ ∈ stratumVs p r s)).sum (stratumDim p)

/-- Irreducible representation degree assigned to $\mu \in \Lambda_2(r)$ at level $r$. -/
def irrepDimSGr (p r : ℕ) (μ : YoungDiagram) : ℕ :=
  if μ ∈ stratumW0 p r then 1
  else ((Finset.Icc 1 (r - 1)).filter (fun s ↦ μ ∈ stratumWs p r s)).sum (stratumDim p)

theorem irrepDimGr_of_mem_stratumV0 {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) :
    irrepDimGr p r μ = 1 := by
  simp [irrepDimGr, hμ]

theorem irrepDimGr_of_mem_stratumVs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) :
    irrepDimGr p r μ = p ^ (s - 1) * (p - 1) := by
  have hnot0 : μ ∉ stratumV0 p r :=
    Finset.disjoint_right.mp (disjoint_stratumV0_stratumVs hodd hp hs) hμ
  have hif : irrepDimGr p r μ =
      ((Finset.Icc 1 r).filter (fun s' ↦ μ ∈ stratumVs p r s')).sum (stratumDim p) := by
    simp [irrepDimGr, hnot0]
  rw [hif]
  have hfilt : (Finset.Icc 1 r).filter (fun s' ↦ μ ∈ stratumVs p r s') = {s} := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨hs', hμ'⟩
      by_contra hne
      have hdisj := pairwiseDisjoint_stratumVs (r := r) hp
        (by simp [hs']) (by simp [hs, hsr]) hne
      exact Finset.disjoint_left.mp hdisj hμ' hμ
    · rintro rfl
      exact ⟨⟨hs, hsr⟩, hμ⟩
  rw [hfilt, Finset.sum_singleton, stratumDim_of_pos p hs]

theorem irrepDimSGr_of_mem_stratumW0 {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumW0 p r) :
    irrepDimSGr p r μ = 1 := by
  simp [irrepDimSGr, stratumW0_eq_stratumV0] at hμ ⊢
  simp [hμ]

theorem irrepDimSGr_of_mem_stratumWs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s + 1 ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    irrepDimSGr p r μ = p ^ (s - 1) * (p - 1) := by
  have hnot0 : μ ∉ stratumV0 p r :=
    Finset.disjoint_right.mp (disjoint_stratumW0_stratumWs hodd hp hs) hμ
  have hif : irrepDimSGr p r μ =
      ((Finset.Icc 1 (r - 1)).filter (fun s' ↦ μ ∈ stratumWs p r s')).sum (stratumDim p) := by
    simp [irrepDimSGr, hnot0]
  rw [hif]
  have hfilt : (Finset.Icc 1 (r - 1)).filter (fun s' ↦ μ ∈ stratumWs p r s') = {s} := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨hs', hμ'⟩
      by_contra hne
      have hdisj := pairwiseDisjoint_stratumWs (r := r) hp
        (by simp [hs']) (by simp [hs]; omega) hne
      exact Finset.disjoint_left.mp hdisj hμ' hμ
    · rintro rfl
      exact ⟨⟨hs, by omega⟩, hμ⟩
  rw [hfilt, Finset.sum_singleton, stratumDim_of_pos p hs]

private theorem geom_sum_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) * (p - 1) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp
      have h2 : 1 ≤ p ^ n * p := Nat.mul_pos h1 hp
      zify [hp, h1, h2]
      ring

private theorem sum_Icc_stratum_sq {p r m : ℕ} (hp : 3 ≤ p) (hm : m ≤ r) :
    ∑ s ∈ Finset.Icc 1 m, p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 =
      unitOrder p r * (p ^ m - 1) := by
  have hp1 : 1 ≤ p := by omega
  have hr_cases : m = 0 ∨ 1 ≤ r := by omega
  rcases hr_cases with rfl | hr
  · simp
  have hterm : ∀ s ∈ Finset.Icc 1 m,
      p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 =
        unitOrder p r * (p ^ (s - 1) * (p - 1)) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hexp : (r - s) + (s - 1) = r - 1 := by omega
    rw [unitOrder_def]
    calc
      p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2
        = (p ^ (r - s) * p ^ (s - 1)) * (p - 1) * (p ^ (s - 1) * (p - 1)) := by ring
      _ = p ^ (r - 1) * (p - 1) * (p ^ (s - 1) * (p - 1)) := by rw [← pow_add, hexp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hbij : ∑ s ∈ Finset.Icc 1 m, p ^ (s - 1) * (p - 1) =
      ∑ i ∈ Finset.range m, p ^ i * (p - 1) := by
    refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s _; rfl
  rw [hbij, ← Finset.sum_mul, geom_sum_mul_sub_one hp1 m]

/-- Burnside sum-of-squares identity for $\Lambda_1(r)$:
$\sum_{\mu \in \Lambda_1(r)} (\dim \mu)^2 = p^r \cdot p^{r - 1}(p - 1)$. -/
theorem sum_sq_irrepDimGr {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) :
    ∑ μ ∈ lambda1Level p r, irrepDimGr p r μ ^ 2 = p ^ r * unitOrder p r := by
  have hdisj : Disjoint (stratumV0 p r) ((Finset.Icc 1 r).biUnion (stratumVs p r)) := by
    rw [Finset.disjoint_biUnion_right]
    intro s hs
    rw [Finset.mem_Icc] at hs
    exact disjoint_stratumV0_stratumVs hodd hp hs.1
  rw [lambda1Level, Finset.sum_union hdisj]
  have hsum0 : ∑ μ ∈ stratumV0 p r, irrepDimGr p r μ ^ 2 = unitOrder p r := by
    have h1 : ∀ μ ∈ stratumV0 p r, irrepDimGr p r μ ^ 2 = 1 := fun μ hμ ↦ by
      rw [irrepDimGr_of_mem_stratumV0 hμ]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_stratumV0, smul_eq_mul, mul_one]
  rw [hsum0, Finset.sum_biUnion (pairwiseDisjoint_stratumVs hp)]
  have hsums : ∀ s ∈ Finset.Icc 1 r,
      (∑ μ ∈ stratumVs p r s, irrepDimGr p r μ ^ 2) =
        p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hval : ∀ μ ∈ stratumVs p r s, irrepDimGr p r μ ^ 2 = (p ^ (s - 1) * (p - 1)) ^ 2 :=
      fun μ hμ ↦ by rw [irrepDimGr_of_mem_stratumVs hodd hp hs.1 hs.2 hμ]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_stratumVs hp hs.1, smul_eq_mul]
  rw [Finset.sum_congr rfl hsums, sum_Icc_stratum_sq hp le_rfl]
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  calc
    unitOrder p r + unitOrder p r * (p ^ r - 1)
      = unitOrder p r * (1 + (p ^ r - 1)) := by ring
    _ = p ^ r * unitOrder p r := by rw [Nat.add_sub_cancel' h1, mul_comm]

/-- Burnside sum-of-squares identity for $\Lambda_2(r)$:
$\sum_{\mu \in \Lambda_2(r)} (\dim \mu)^2 = p^{r - 1} \cdot p^{r - 1}(p - 1)$. -/
theorem sum_sq_irrepDimSGr {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) :
    ∑ μ ∈ lambda2Level p r, irrepDimSGr p r μ ^ 2 = p ^ (r - 1) * unitOrder p r := by
  have hdisj : Disjoint (stratumW0 p r) ((Finset.Icc 1 (r - 1)).biUnion (stratumWs p r)) := by
    rw [Finset.disjoint_biUnion_right]
    intro s hs
    rw [Finset.mem_Icc] at hs
    exact disjoint_stratumW0_stratumWs hodd hp hs.1
  rw [lambda2Level, Finset.sum_union hdisj]
  have hsum0 : ∑ μ ∈ stratumW0 p r, irrepDimSGr p r μ ^ 2 = unitOrder p r := by
    have h1 : ∀ μ ∈ stratumW0 p r, irrepDimSGr p r μ ^ 2 = 1 := fun μ hμ ↦ by
      rw [irrepDimSGr_of_mem_stratumW0 hμ]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_stratumW0, smul_eq_mul, mul_one]
  rw [hsum0, Finset.sum_biUnion (pairwiseDisjoint_stratumWs hp)]
  have hsums : ∀ s ∈ Finset.Icc 1 (r - 1),
      (∑ μ ∈ stratumWs p r s, irrepDimSGr p r μ ^ 2) =
        p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    have hval : ∀ μ ∈ stratumWs p r s, irrepDimSGr p r μ ^ 2 = (p ^ (s - 1) * (p - 1)) ^ 2 :=
      fun μ hμ ↦ by rw [irrepDimSGr_of_mem_stratumWs hodd hp hs.1 (by omega) hμ]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_stratumWs hp hs.1 (by omega), smul_eq_mul]
  rw [Finset.sum_congr rfl hsums, sum_Icc_stratum_sq hp (Nat.sub_le r 1)]
  have h1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p (by omega)
  calc
    unitOrder p r + unitOrder p r * (p ^ (r - 1) - 1)
      = unitOrder p r * (1 + (p ^ (r - 1) - 1)) := by ring
    _ = p ^ (r - 1) * unitOrder p r := by rw [Nat.add_sub_cancel' h1, mul_comm]

/-! ### Part 5: Remark 1 Balanced Base-$p$ Bijection $k' \leftrightarrow l$ -/

/-- Unsigned digit bijection $\nu : \mathrm{Fin}\;p \to \mathrm{Fin}\;p$ corresponding to the
signed digit $d = c - (p - 1)/2 \in [-(p - 1)/2, (p - 1)/2]$ in Remark 1:
$d = 0 \mapsto 0$, $d = -j < 0 \mapsto 2j$, and $d = +j > 0 \mapsto 2j - 1$. -/
def digitNu (p : ℕ) (hodd : Odd p) (c : Fin p) : Fin p :=
  let h := (p - 1) / 2
  if hc0 : c.1 = h then
    ⟨0, by rcases hodd with ⟨k, hk⟩; omega⟩
  else if hclt : c.1 < h then
    ⟨2 * (h - c.1), by rcases hodd with ⟨k, hk⟩; omega⟩
  else
    ⟨2 * (c.1 - h) - 1, by
      have : h < c.1 := by omega
      rcases hodd with ⟨k, hk⟩
      omega⟩

/-- Signed balanced digit $d = c - (p - 1)/2 \in [-(p - 1)/2, (p - 1)/2]$. -/
def signedBalancedDigit (p : ℕ) (c : Fin p) : ℤ :=
  (c.1 : ℤ) - ((p - 1) / 2 : ℕ)

/-- Agreement of `digitNu` with the three-branch formula of Remark 1 (`Paper2rsl.tex`,
lines 194–199, 208–213) in terms of $d = \mathrm{signedBalancedDigit}\;p\;c$. -/
theorem digitNu_val_eq_remark1 {p : ℕ} (hodd : Odd p) (c : Fin p) :
    ((digitNu p hodd c).1 : ℤ) =
      if signedBalancedDigit p c = 0 then 0
      else if signedBalancedDigit p c < 0 then 2 * (-signedBalancedDigit p c)
      else 2 * signedBalancedDigit p c - 1 := by
  simp only [digitNu, signedBalancedDigit]
  rcases hodd with ⟨k, hk⟩
  split_ifs <;> simp only [] <;> omega

theorem digitNu_injective {p : ℕ} (hodd : Odd p) : Function.Injective (digitNu p hodd) := by
  intro c₁ c₂ h
  have hv : (digitNu p hodd c₁).1 = (digitNu p hodd c₂).1 := congrArg Fin.val h
  simp only [digitNu] at hv
  rcases hodd with ⟨k, hk⟩
  ext
  split_ifs at hv <;> simp only [] at hv <;> omega

/-- Base-$p$ evaluation $\sum_{i = 1}^m p^{m - i} \nu(d_i) < p^m$ on the offset
$u = k' - \mathrm{legMin} \in \mathrm{Fin}\;(p^m)$. -/
def nuBaseSum (p : ℕ) (hodd : Odd p) : (m : ℕ) → Fin (p ^ m) → Fin (p ^ m)
  | 0, u => u
  | m + 1, u =>
      have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
      let q : Fin (p ^ m) := ⟨u.1 / p, by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ, mul_comm] using u.2⟩
      let r : Fin p := ⟨u.1 % p, Nat.mod_lt u.1 hp_pos⟩
      ⟨p * (nuBaseSum p hodd m q).1 + (digitNu p hodd r).1, by
        have hq := (nuBaseSum p hodd m q).2
        have hr := (digitNu p hodd r).2
        rw [pow_succ']
        nlinarith⟩

theorem nuBaseSum_injective {p : ℕ} (hodd : Odd p) :
    ∀ m : ℕ, Function.Injective (nuBaseSum p hodd m)
  | 0 => fun _ _ h ↦ h
  | m + 1 => by
      intro u₁ u₂ h
      have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
      have hv : (nuBaseSum p hodd (m + 1) u₁).1 = (nuBaseSum p hodd (m + 1) u₂).1 :=
        congrArg Fin.val h
      simp only [nuBaseSum] at hv
      have hr₁ := (digitNu p hodd ⟨u₁.1 % p, Nat.mod_lt _ hp_pos⟩).2
      have hr₂ := (digitNu p hodd ⟨u₂.1 % p, Nat.mod_lt _ hp_pos⟩).2
      have hrem_val : (digitNu p hodd ⟨u₁.1 % p, Nat.mod_lt _ hp_pos⟩).1 =
          (digitNu p hodd ⟨u₂.1 % p, Nat.mod_lt _ hp_pos⟩).1 := by
        have hmod := congrArg (· % p) hv
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using hmod
      let q₁ : Fin (p ^ m) := ⟨u₁.1 / p, by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ, mul_comm] using u₁.2⟩
      let q₂ : Fin (p ^ m) := ⟨u₂.1 / p, by
        apply Nat.div_lt_of_lt_mul
        simpa [pow_succ, mul_comm] using u₂.2⟩
      have hquot_val : (nuBaseSum p hodd m q₁).1 = (nuBaseSum p hodd m q₂).1 := by
        rw [hrem_val] at hv
        exact Nat.eq_of_mul_eq_mul_left hp_pos (Nat.add_right_cancel hv)
      have hrem : u₁.1 % p = u₂.1 % p :=
        congrArg Fin.val (digitNu_injective hodd (Fin.ext hrem_val))
      have hquot : u₁.1 / p = u₂.1 / p :=
        congrArg Fin.val (nuBaseSum_injective hodd m (Fin.ext hquot_val))
      ext
      rw [← Nat.div_add_mod u₁.1 p, ← Nat.div_add_mod u₂.1 p, hquot, hrem]

/-- Remark 1 map assigning to the leg offset $u = k' - \mathrm{legMin} \in
\mathrm{Fin}\;(p^m)$ the primitive-idempotent index
$l = \bigl((p - 1) \sum_{i = 1}^m p^{m - i} \nu(d_i)\bigr) \bmod p^m \in \mathrm{Fin}\;(p^m)$. -/
def legOffsetToIdempotentIndex (p m : ℕ) (hodd : Odd p) (u : Fin (p ^ m)) : Fin (p ^ m) :=
  have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
  ⟨((p - 1) * (nuBaseSum p hodd m u).1) % (p ^ m), Nat.mod_lt _ (pow_pos hp_pos m)⟩

theorem legOffsetToIdempotentIndex_injective {p m : ℕ} (hodd : Odd p) :
    Function.Injective (legOffsetToIdempotentIndex p m hodd) := by
  intro u₁ u₂ h
  have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
  have hv : ((p - 1) * (nuBaseSum p hodd m u₁).1) % (p ^ m) =
      ((p - 1) * (nuBaseSum p hodd m u₂).1) % (p ^ m) := congrArg Fin.val h
  rcases Nat.eq_or_lt_of_le hp_pos with hp1 | hp2
  · subst hp1
    ext
    have h₁ := u₁.2
    have h₂ := u₂.2
    simp at h₁ h₂
    omega
  · have hcop_p : Nat.Coprime (p - 1) p :=
      (Nat.coprime_self_sub_left hp_pos).mpr (Nat.coprime_one_left p)
    have hcop : Nat.Coprime (p ^ m) (p - 1) := (hcop_p.pow_right m).symm
    have hmod : Nat.ModEq (p ^ m) (nuBaseSum p hodd m u₁).1 (nuBaseSum p hodd m u₂).1 :=
      Nat.ModEq.cancel_left_of_coprime hcop hv
    rw [Nat.ModEq, Nat.mod_eq_of_lt (nuBaseSum p hodd m u₁).2,
      Nat.mod_eq_of_lt (nuBaseSum p hodd m u₂).2] at hmod
    exact nuBaseSum_injective hodd m (Fin.ext hmod)

/-- Canonical bijection $u \leftrightarrow l$ on `Fin (p ^ m)` from Remark 1. -/
noncomputable def legOffsetToIdempotentEquiv (p m : ℕ) (hodd : Odd p) :
    Fin (p ^ m) ≃ Fin (p ^ m) :=
  Equiv.ofBijective (legOffsetToIdempotentIndex p m hodd)
    ((Finite.injective_iff_bijective).mp (legOffsetToIdempotentIndex_injective hodd))

@[simp]
theorem legOffsetToIdempotentEquiv_apply (p m : ℕ) (hodd : Odd p) (u : Fin (p ^ m)) :
    legOffsetToIdempotentEquiv p m hodd u = legOffsetToIdempotentIndex p m hodd u := by rfl

/-- At the central leg offset $u = (p^m - 1) / 2$ (corresponding to $k' = (k - 1)/2$, Type 1 of
Section 3.1), all signed balanced digits vanish and $l = 0$. -/
theorem legOffsetToIdempotentIndex_midpoint (p m : ℕ) (hodd : Odd p) :
    (legOffsetToIdempotentIndex p m hodd
      ⟨(p ^ m - 1) / 2, by
        have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
        have hpow_pos : 1 ≤ p ^ m := pow_pos hp_pos m
        omega⟩).1 = 0 := by
  have hp_pos : 0 < p := by rcases hodd with ⟨k, hk⟩; omega
  have hnu_mid : ∀ m' : ℕ, (nuBaseSum p hodd m'
      ⟨(p ^ m' - 1) / 2, by
        have hpow_pos : 1 ≤ p ^ m' := pow_pos hp_pos m'
        omega⟩).1 = 0 := by
    intro m'
    induction m' with
    | zero => simp [nuBaseSum]
    | succ m' ih =>
        simp only [nuBaseSum]
        rcases hodd with ⟨k, hk⟩
        have hpow_odd : Odd (p ^ m') := Odd.pow ⟨k, hk⟩
        rcases hpow_odd with ⟨q, hq⟩
        have hprod : (2 * q + 1) * (2 * k + 1) = 2 * ((2 * k + 1) * q + k) + 1 := by ring
        have hhalf : ((2 * q + 1) * (2 * k + 1) - 1) / 2 = (2 * k + 1) * q + k := by
          rw [hprod]
          omega
        have hdiv : (p ^ (m' + 1) - 1) / 2 / p = (p ^ m' - 1) / 2 := by
          rw [pow_succ, hq, hk, hhalf]
          have hlt : k < 2 * k + 1 := by omega
          have hq2 : (2 * q + 1 - 1) / 2 = q := by omega
          rw [hq2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
        have hmod : (p ^ (m' + 1) - 1) / 2 % p = (p - 1) / 2 := by
          rw [pow_succ, hq, hk, hhalf, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hq_val : (nuBaseSum p ⟨k, hk⟩ m' ⟨(p ^ (m' + 1) - 1) / 2 / p, by
            apply Nat.div_lt_of_lt_mul
            have hpow_pos : 1 ≤ p ^ (m' + 1) := pow_pos hp_pos (m' + 1)
            have : (p ^ (m' + 1) - 1) / 2 < p ^ (m' + 1) := by omega
            simpa [pow_succ, mul_comm] using this⟩).1 = 0 := by
          rw [← ih]
          congr 2
          exact Fin.ext hdiv
        have hr_eq : (digitNu p ⟨k, hk⟩ ⟨(p ^ (m' + 1) - 1) / 2 % p,
            Nat.mod_lt _ hp_pos⟩).1 = 0 := by
          simp [digitNu, hmod]
        rw [hq_val, hr_eq]
        simp
  simp [legOffsetToIdempotentIndex, hnu_mid m]

/-- Concrete verification of Example 3.7 (`Paper2rsl.tex`, lines 573–614): for $p = 3, r = 3,
s = 1$ ($W^3_1$, $m = r - s = 2$, $\mathrm{legMin} = 3$), the leg values $k = 3, 4, 5, 6, 7, 8,
9, 10, 11$ map to the exact idempotent indices $l = [7, 3, 5, 4, 0, 2, 1, 6, 8]$. -/
theorem example_3_7_idempotentIndices :
    List.map (fun u : Fin 9 ↦ (legOffsetToIdempotentIndex 3 2 ⟨1, rfl⟩ u).1)
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] =
      [7, 3, 5, 4, 0, 2, 1, 6, 8] := by
  decide

end Papers.arxiv_2507_00580
