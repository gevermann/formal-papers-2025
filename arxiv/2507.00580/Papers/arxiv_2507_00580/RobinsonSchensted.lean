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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2507_00580.Tableaux
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robinson-Schensted Correspondences and $p$-Knuth Equivalence for $G_r$ and $SG_r$

This module formalizes the second half of Section 3 (including Subsection 3.2) of M. Parvathi,
A. Tamilselvi, and D. Hepsi, *Study of $p$-Young tableaux, Robinson-Schensted correspondence and
the lacunary Cauchy identity of group algebras $KG_r$ and $KSG_r$* (`arXiv:2507.00580v1`):

- **Robinson-Schensted maps $h$ and $h'$**: explicit maps `rsMapGr` and `rsMapSGr` sending
  same-shape pairs of standard $p$-Young tableaux at level $r$ (`SYTpPairGr p r` and
  `SYTpPairSGr p r`) to elements of $G_r$ and $SG_r$, covering $V^r_0$, Case (a), Case (b)
  Types 1–3, $W^r_0$, and $W^r_s$ ($1 \le s \le r - 1$).
- **Theorems 3.4 & 3.6**: bijectivity of `rsMapGr` and `rsMapSGr`, packaged as equivalences
  `rsEquivGr : SYTpPairGr p r ≃ GroupGr p r` and `rsEquivSGr : SYTpPairSGr p r ≃ GroupSGr p r`,
  together with concrete verification of the Example 3.5 group images in $G_3$, Example 3.7
  matrix entries and Remark-1 indices in $SG_3$, and the all-$r$ infinite-union counterexample
  justifying fixed-level indexing $\Lambda_1(r)$ and $\Lambda_2(r)$.
- **Subsection 3.2 Properties**: Theorem 3.8 on pair transposition
  $(P_i, P_j) \mapsto (P_j, P_i)$, Definitions 3.9 & 3.10 of $p$-Knuth and $p$-dual Knuth
  relations and equivalences, and Theorems 3.11 & 3.12 proving invariance (and exact `iff`
  characterization) of the first ($P_i$) and second ($P_j$) tableaux.

## Main declarations

- `Papers.arxiv_2507_00580.SYTpPairGr`, `Papers.arxiv_2507_00580.SYTpPairSGr`: same-shape
  pairs of standard $p$-Young tableaux at level $r$ for $G_r$ and $SG_r$.
- `Papers.arxiv_2507_00580.rsMapGr`, `Papers.arxiv_2507_00580.rsEquivGr`,
  `Papers.arxiv_2507_00580.rsMapSGr`, `Papers.arxiv_2507_00580.rsEquivSGr`: the
  Robinson-Schensted bijections $h$ and $h'$ (Theorems 3.4 and 3.6).
- `Papers.arxiv_2507_00580.rsMapGr_swap_of_mem_stratumVs`,
  `Papers.arxiv_2507_00580.rsMapSGr_swap_of_mem_stratumWs`: Theorem 3.8.
- `Papers.arxiv_2507_00580.PKnuthStepGr`, `Papers.arxiv_2507_00580.PKnuthEquivGr`,
  `Papers.arxiv_2507_00580.PDualKnuthStepGr`, `Papers.arxiv_2507_00580.PDualKnuthEquivGr`:
  Definitions 3.9 & 3.10 and Theorems 3.11 & 3.12 (along with $SG_r$ counterparts).

## Source correspondence

- `Paper2rsl.tex`, lines 414–446 (map $h$ & Theorem 3.4): `rsMapGr`, `rsMapGr_bijective`,
  `rsEquivGr`.
- `Paper2rsl.tex`, lines 464–543 (Example 3.5 group images): `example_3_5_group_images`.
- `Paper2rsl.tex`, lines 546–614 (map $h'$, Theorem 3.6 & Example 3.7): `rsMapSGr`,
  `rsMapSGr_bijective`, `rsEquivSGr`, `example_3_7_central_matrix`.
- `Paper2rsl.tex`, lines 617–645 (Theorem 3.8, Definitions 3.9–3.10, Theorems 3.11–3.12):
  `rsMapGr_swap_of_mem_stratumVs`, `rsMapSGr_swap_of_mem_stratumWs`, `PKnuthStepGr`,
  `PKnuthEquivGr`, `PDualKnuthStepGr`, `PDualKnuthEquivGr`,
  `pKnuthEquivGr_iff_firstTableau_eq`, `pDualKnuthEquivGr_iff_secondTableau_eq`,
  `pKnuthEquivSGr_iff_firstTableau_eq`, `pDualKnuthEquivSGr_iff_secondTableau_eq`.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Same-Shape $\mathrm{SYT}_p$ Pair Carriers and Finite Cardinalities -/

/-- Sigma type $\bigsqcup_{\mu \in \Lambda_1(r)} \mathrm{SYT}_p(\mu) \times \mathrm{SYT}_p(\mu)$
of pairs of standard $p$-Young tableaux of the same shape at level $r$ for $G_r$ (shapes outside
`sytpShapesGr p r` have empty `SYTpGr p r μ`). -/
abbrev SYTpPairGr (p r : ℕ) : Type :=
  Σ μ : YoungDiagram, SYTpGr p r μ × SYTpGr p r μ

/-- Sigma type $\bigsqcup_{\mu \in \Lambda_2(r)} \mathrm{SYT}_p(\mu) \times \mathrm{SYT}_p(\mu)$
of pairs of standard $p$-Young tableaux of the same shape at level $r$ for $SG_r$. -/
abbrev SYTpPairSGr (p r : ℕ) : Type :=
  Σ μ : YoungDiagram, SYTpSGr p r μ × SYTpSGr p r μ

/-- Canonical equivalence restricting the shape index of `SYTpPairGr p r` to `sytpShapesGr p r`. -/
def sytpPairGrSubtypeEquiv (p r : ℕ) :
    SYTpPairGr p r ≃ Σ μ : {μ // μ ∈ sytpShapesGr p r}, SYTpGr p r μ.1 × SYTpGr p r μ.1 where
  toFun x := ⟨⟨x.1, x.2.1.mem_sytpShapesGr⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv y := by rcases y with ⟨⟨μ, hμ⟩, pq⟩; rfl

/-- Canonical equivalence restricting the shape index of `SYTpPairSGr p r` to
`sytpShapesSGr p r`. -/
def sytpPairSGrSubtypeEquiv (p r : ℕ) :
    SYTpPairSGr p r ≃ Σ μ : {μ // μ ∈ sytpShapesSGr p r}, SYTpSGr p r μ.1 × SYTpSGr p r μ.1 where
  toFun x := ⟨⟨x.1, x.2.1.mem_sytpShapesSGr⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv y := by rcases y with ⟨⟨μ, hμ⟩, pq⟩; rfl

/-- Finite type structure on `SYTpPairGr p r` when $p \ge 3$ is odd. -/
@[instance_reducible]
noncomputable def fintypeSYTpPairGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) :
    Fintype (SYTpPairGr p r) := by
  let _ : ∀ μ, Fintype (SYTpGr p r μ) := fintypeSYTpGr hodd hp r
  exact Fintype.ofEquiv _ (sytpPairGrSubtypeEquiv p r).symm

/-- Finite type structure on `SYTpPairSGr p r` when $p \ge 3$ is odd. -/
@[instance_reducible]
noncomputable def fintypeSYTpPairSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) :
    Fintype (SYTpPairSGr p r) := by
  let _ : ∀ μ, Fintype (SYTpSGr p r μ) := fintypeSYTpSGr hodd hp r
  exact Fintype.ofEquiv _ (sytpPairSGrSubtypeEquiv p r).symm

private theorem geom_sum_mul_pred {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) * (p - 1) = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp
      have h2 : 1 ≤ p ^ n * p := Nat.mul_pos h1 hp
      zify [hp, h1, h2]; ring

private theorem sum_Icc_stratum_sq_aux {p r m : ℕ} (hp : 3 ≤ p) (hm : m ≤ r) :
    ∑ s ∈ Finset.Icc 1 m, p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 =
      unitOrder p r * (p ^ m - 1) := by
  have hp1 : 1 ≤ p := by omega
  rcases (by omega : m = 0 ∨ 1 ≤ r) with rfl | _
  · simp
  have hterm : ∀ s ∈ Finset.Icc 1 m,
      p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 =
        unitOrder p r * (p ^ (s - 1) * (p - 1)) := by
    intro s hs; rw [Finset.mem_Icc] at hs
    have hexp : (r - s) + (s - 1) = r - 1 := by omega
    rw [unitOrder_def]
    calc p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2
        = (p ^ (r - s) * p ^ (s - 1)) * (p - 1) * (p ^ (s - 1) * (p - 1)) := by ring
      _ = p ^ (r - 1) * (p - 1) * (p ^ (s - 1) * (p - 1)) := by rw [← pow_add, hexp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hbij : ∑ s ∈ Finset.Icc 1 m, p ^ (s - 1) * (p - 1) =
      ∑ i ∈ Finset.range m, p ^ i * (p - 1) := by
    refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij, ← Finset.sum_mul, geom_sum_mul_pred hp1 m]

/-- Exact cardinality of `SYTpPairGr p r`, matching $|G_r| = p^r \cdot p^{r - 1}(p - 1)$. -/
theorem card_sytpPairGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) :
    Nat.card (SYTpPairGr p r) = p ^ r * unitOrder p r := by
  let _ : ∀ μ, Fintype (SYTpGr p r μ) := fintypeSYTpGr hodd hp r
  rw [Nat.card_congr (sytpPairGrSubtypeEquiv p r), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard_pair : ∀ μ : {μ // μ ∈ sytpShapesGr p r},
      Fintype.card (SYTpGr p r μ.1 × SYTpGr p r μ.1) = irrepDimGr p r μ.1 ^ 2 := fun ⟨μ, hμ⟩ ↦ by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, card_sytpGr hodd hp r hμ, sq]
  simp_rw [hcard_pair, Finset.univ_eq_attach]
  rw [Finset.sum_attach (sytpShapesGr p r) (fun μ ↦ irrepDimGr p r μ ^ 2), sytpShapesGr_def]
  have hdisj : Disjoint (stratumV0 p r) ((Finset.Icc 1 r).biUnion (stratumVs p r)) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun s hs ↦ disjoint_stratumV0_stratumVs hodd hp (Finset.mem_Icc.mp hs).1
  rw [Finset.sum_union hdisj, Finset.sum_biUnion (pairwiseDisjoint_stratumVs hp)]
  have h0 : ∑ μ ∈ stratumV0 p r, irrepDimGr p r μ ^ 2 = unitOrder p r := by
    have h1 : ∀ μ ∈ stratumV0 p r, irrepDimGr p r μ ^ 2 = 1 :=
      fun μ hμ ↦ by rw [irrepDimGr_of_mem_stratumV0 hμ]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_stratumV0, smul_eq_mul, mul_one]
  have hs_sum : ∀ s ∈ Finset.Icc 1 r,
      (∑ μ ∈ stratumVs p r s, irrepDimGr p r μ ^ 2) =
        p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 := by
    intro s hs; rw [Finset.mem_Icc] at hs
    have hv : ∀ μ ∈ stratumVs p r s, irrepDimGr p r μ ^ 2 = (p ^ (s - 1) * (p - 1)) ^ 2 :=
      fun μ hμ ↦ by rw [irrepDimGr_of_mem_stratumVs hodd hp hs.1 hs.2 hμ]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, card_stratumVs hp hs.1, smul_eq_mul]
  rw [h0, Finset.sum_congr rfl hs_sum, sum_Icc_stratum_sq_aux hp le_rfl]
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  calc unitOrder p r + unitOrder p r * (p ^ r - 1)
      = unitOrder p r * (1 + (p ^ r - 1)) := by ring
    _ = p ^ r * unitOrder p r := by rw [Nat.add_sub_cancel' h1, mul_comm]

/-- Exact cardinality of `SYTpPairSGr p r`, matching $|SG_r| = p^{r - 1} \cdot p^{r - 1}(p - 1)$. -/
theorem card_sytpPairSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) :
    Nat.card (SYTpPairSGr p r) = p ^ (r - 1) * unitOrder p r := by
  let _ : ∀ μ, Fintype (SYTpSGr p r μ) := fintypeSYTpSGr hodd hp r
  rw [Nat.card_congr (sytpPairSGrSubtypeEquiv p r), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard_pair : ∀ μ : {μ // μ ∈ sytpShapesSGr p r},
      Fintype.card (SYTpSGr p r μ.1 × SYTpSGr p r μ.1) = irrepDimSGr p r μ.1 ^ 2 := fun ⟨μ, hμ⟩ ↦ by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, card_sytpSGr hodd hp r hμ, sq]
  simp_rw [hcard_pair, Finset.univ_eq_attach]
  rw [Finset.sum_attach (sytpShapesSGr p r) (fun μ ↦ irrepDimSGr p r μ ^ 2), sytpShapesSGr_def]
  have hdisj : Disjoint (stratumW0 p r) ((Finset.Icc 1 (r - 1)).biUnion (stratumWs p r)) := by
    rw [Finset.disjoint_biUnion_right]
    exact fun s hs ↦ disjoint_stratumW0_stratumWs hodd hp (Finset.mem_Icc.mp hs).1
  rw [Finset.sum_union hdisj, Finset.sum_biUnion (pairwiseDisjoint_stratumWs hp)]
  have h0 : ∑ μ ∈ stratumW0 p r, irrepDimSGr p r μ ^ 2 = unitOrder p r := by
    have h1 : ∀ μ ∈ stratumW0 p r, irrepDimSGr p r μ ^ 2 = 1 :=
      fun μ hμ ↦ by rw [irrepDimSGr_of_mem_stratumW0 hμ]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_stratumW0, smul_eq_mul, mul_one]
  have hs_sum : ∀ s ∈ Finset.Icc 1 (r - 1),
      (∑ μ ∈ stratumWs p r s, irrepDimSGr p r μ ^ 2) =
        p ^ (r - s) * (p ^ (s - 1) * (p - 1)) ^ 2 := by
    intro s hs; rw [Finset.mem_Icc] at hs
    have hv : ∀ μ ∈ stratumWs p r s, irrepDimSGr p r μ ^ 2 = (p ^ (s - 1) * (p - 1)) ^ 2 :=
      fun μ hμ ↦ by rw [irrepDimSGr_of_mem_stratumWs hodd hp hs.1 (by omega) hμ]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, card_stratumWs hp hs.1 (by omega), smul_eq_mul]
  rw [h0, Finset.sum_congr rfl hs_sum, sum_Icc_stratum_sq_aux hp (Nat.sub_le r 1)]
  have h1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p (by omega)
  calc unitOrder p r + unitOrder p r * (p ^ (r - 1) - 1)
      = unitOrder p r * (1 + (p ^ (r - 1) - 1)) := by ring
    _ = p ^ (r - 1) * unitOrder p r := by rw [Nat.add_sub_cancel' h1, mul_comm]

/-! ### Part 2: Robinson-Schensted Maps $h$ (`rsMapGr`) and $h'$ (`rsMapSGr`) -/

/-- Matrix-unit group element $\tau^{-(i - 1)} g^{p^{r - s}} \tau^* \tau^{j - 1}
\tau^{l p^{s - 1}(p - 1)} \in G_r$ appearing in Cases (a) & (b) of Section 3.1. -/
def rsMatrixElementGr {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (s i j l : ℕ) : GroupGr p r :=
  genTau t ^ (-((i - 1 : ℕ) : ℤ)) * genG p r ^ (p ^ (r - s)) * tauStar t *
    genTau t ^ (j - 1) * genTau t ^ (l * (p ^ (s - 1) * (p - 1)))

/-- Matrix-unit group element $\tau^{-(i - 1)} (g^p)^{p^{r - s - 1}} \tau^* \tau^{j - 1}
\tau^{l p^{s - 1}(p - 1)} \in SG_r$ appearing in Types 1–3 for $SG_r$. -/
def rsMatrixElementSGr {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (s i j l : ℕ) : GroupSGr p r :=
  genTauSG t ^ (-((i - 1 : ℕ) : ℤ)) * genGp p r ^ (p ^ (r - s - 1)) * tauStarSG t *
    genTauSG t ^ (j - 1) * genTauSG t ^ (l * (p ^ (s - 1) * (p - 1)))

theorem rsMatrixElementGr_def {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (s i j l : ℕ) :
    rsMatrixElementGr t s i j l =
      genTau t ^ (-((i - 1 : ℕ) : ℤ)) * genG p r ^ (p ^ (r - s)) * tauStar t *
        genTau t ^ (j - 1) * genTau t ^ (l * (p ^ (s - 1) * (p - 1))) := by rfl

theorem rsMatrixElementSGr_def {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (s i j l : ℕ) :
    rsMatrixElementSGr t s i j l =
      genTauSG t ^ (-((i - 1 : ℕ) : ℤ)) * genGp p r ^ (p ^ (r - s - 1)) * tauStarSG t *
        genTauSG t ^ (j - 1) * genTauSG t ^ (l * (p ^ (s - 1) * (p - 1))) := by rfl

/-- Coercing `rsMatrixElementSGr` to $G_r$ for $s + 1 \le r$ yields `rsMatrixElementGr`. -/
theorem coe_rsMatrixElementSGr {p r : ℕ} (t : (ZMod (p ^ r))ˣ) {s : ℕ} (hsr : s + 1 ≤ r)
    (i j l : ℕ) :
    (rsMatrixElementSGr t s i j l : GroupGr p r) = rsMatrixElementGr t s i j l := by
  have hexp : p * p ^ (r - s - 1) = p ^ (r - s) := by
    have hsub : r - s = (r - s - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ']
  simp only [rsMatrixElementSGr, rsMatrixElementGr, Subgroup.coe_mul, Subgroup.coe_pow,
    Subgroup.coe_zpow, coe_genTauSG, coe_genGp, coe_tauStarSG, ← pow_mul, hexp]

theorem legOffset_vs_lt {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) {μ : YoungDiagram}
    (hμ : μ ∈ stratumVs p r s) :
    (μ.colLen 0 - 1) - legMinVs p r s < p ^ (r - s) := by
  rcases mem_stratumVs_iff.mp hμ with ⟨k, ⟨hk1, hk2⟩, rfl⟩
  have hlt_sz : k < sizeVs p r s := lt_of_lt_of_le hk2 (legMaxVs_le_sizeVs hp hs)
  rw [colLen_hookDiagram_zero hlt_sz]
  rw [← legMinVs_add_pow_eq_legMaxVs hp hs] at hk2
  omega

theorem legOffset_ws_lt {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r)
    {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    (μ.colLen 0 - 1) - legMinWs p r s < p ^ (r - s) := by
  rcases mem_stratumWs_iff.mp hμ with ⟨k, ⟨hk1, hk2⟩, rfl⟩
  have hlt_sz : k < sizeWs p r s := lt_of_lt_of_le hk2 (legMaxWs_le_sizeWs hp hs)
  rw [colLen_hookDiagram_zero hlt_sz]
  rw [← legMinWs_add_pow_eq_legMaxWs hp hs hsr] at hk2
  omega

/-- The Robinson-Schensted map $h : \mathrm{SYTpPairGr}\;p\;r \to G_r$ (`Paper2rsl.tex`,
lines 414–446):
- On $\mu = \lambda(p^{r - 1}(p - 1), k') \in V^r_0$: $(P_1, P_1) \mapsto \tau^{k' + 1}$.
- On $\mu \in V^r_s$ ($1 \le s \le r$): $(P_i, P_j) \mapsto
  \tau^{-(i - 1)} g^{p^{r - s}} \tau^* \tau^{j - 1} \tau^{l p^{s - 1}(p - 1)}$, where $l$ is the
  Remark 1 primitive-idempotent index of $\mu$. -/
noncomputable def rsMapGr {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    (pair : SYTpPairGr p r) : GroupGr p r :=
  let μ := pair.1
  let P := pair.2.1
  let Q := pair.2.2
  if h0 : μ ∈ stratumV0 p r then
    genTau t ^ ((μ.colLen 0 - 1) + 1)
  else
    have hex : ∃ s ∈ Finset.Icc 1 r, μ ∈ stratumVs p r s := by
      rcases mem_sytpShapesGr_iff.mp P.mem_sytpShapesGr with h0' | hs
      · exact False.elim (h0 h0')
      · exact hs
    let s := Classical.choose hex
    have hs_spec := Classical.choose_spec hex
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_spec.1).1
    let u : Fin (p ^ (r - s)) := ⟨(μ.colLen 0 - 1) - legMinVs p r s,
      legOffset_vs_lt hp hs1 hs_spec.2⟩
    let l := (legOffsetToIdempotentEquiv p (r - s) hodd u).1
    rsMatrixElementGr t s (tableauNumberGr hodd hp r P) (tableauNumberGr hodd hp r Q) l

/-- Note on `Paper2rsl.tex` lines 548–559 vs line 564: the display lines 548–559 printed
$1 \le s \le r - 2$ and omitted the factor $p^{r - s - 1}$ in $k$, whereas the proof of
Theorem 3.6 at line 564 uses the full range $1 \le s \le r - 1$ on $W^r_s$ (with box count
`sizeWs p r s`) together with $W^r_0$. `rsMapSGr` implements the complete map $h'$ across $W^r_0$
and $W^r_s$ ($1 \le s \le r - 1$). -/
noncomputable def rsMapSGr {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    (pair : SYTpPairSGr p r) : GroupSGr p r :=
  let μ := pair.1
  let P := pair.2.1
  let Q := pair.2.2
  if h0 : μ ∈ stratumW0 p r then
    genTauSG t ^ ((μ.colLen 0 - 1) + 1)
  else
    have hex : ∃ s ∈ Finset.Icc 1 (r - 1), μ ∈ stratumWs p r s := by
      rcases mem_sytpShapesSGr_iff.mp P.mem_sytpShapesSGr with h0' | hs
      · exact False.elim (h0 h0')
      · exact hs
    let s := Classical.choose hex
    have hs_spec := Classical.choose_spec hex
    have hs_mem := Finset.mem_Icc.mp hs_spec.1
    let u : Fin (p ^ (r - s)) := ⟨(μ.colLen 0 - 1) - legMinWs p r s,
      legOffset_ws_lt hp hs_mem.1 (by omega) hs_spec.2⟩
    let l := (legOffsetToIdempotentEquiv p (r - s) hodd u).1
    rsMatrixElementSGr t s (tableauNumberSGr hodd hp r P) (tableauNumberSGr hodd hp r Q) l

theorem rsMapGr_of_mem_stratumV0 {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    {k' : ℕ} (hk' : k' < sizeV0 p r)
    (P Q : SYTpGr p r (hookDiagram (sizeV0 p r) k')) :
    rsMapGr hodd hp t ⟨hookDiagram (sizeV0 p r) k', (P, Q)⟩ = genTau t ^ (k' + 1) := by
  have h0 : hookDiagram (sizeV0 p r) k' ∈ stratumV0 p r :=
    mem_stratumV0_iff.mpr ⟨k', hk', rfl⟩
  simp only [rsMapGr, h0, ↓reduceDIte, colLen_hookDiagram_zero hk', Nat.add_sub_cancel]

theorem rsMapSGr_of_mem_stratumW0 {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    {k' : ℕ} (hk' : k' < sizeV0 p r)
    (P Q : SYTpSGr p r (hookDiagram (sizeV0 p r) k')) :
    rsMapSGr hodd hp t ⟨hookDiagram (sizeV0 p r) k', (P, Q)⟩ = genTauSG t ^ (k' + 1) := by
  have h0 : hookDiagram (sizeV0 p r) k' ∈ stratumW0 p r := by
    rw [stratumW0_eq_stratumV0, mem_stratumV0_iff]
    exact ⟨k', hk', rfl⟩
  simp only [rsMapSGr, h0, ↓reduceDIte, colLen_hookDiagram_zero hk', Nat.add_sub_cancel]

theorem rsMapGr_of_mem_stratumVs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    (hs : 1 ≤ s) (hsr : s ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s)
    (P Q : SYTpGr p r μ) :
    rsMapGr hodd hp t ⟨μ, (P, Q)⟩ =
      rsMatrixElementGr t s (tableauNumberGr hodd hp r P) (tableauNumberGr hodd hp r Q)
        (legOffsetToIdempotentEquiv p (r - s) hodd
          ⟨(μ.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp hs hμ⟩).1 := by
  have hnot0 : μ ∉ stratumV0 p r :=
    Finset.disjoint_right.mp (disjoint_stratumV0_stratumVs hodd hp hs) hμ
  simp only [rsMapGr, hnot0, ↓reduceDIte]
  let hex : ∃ x ∈ Finset.Icc 1 r, μ ∈ stratumVs p r x := by
    rcases mem_sytpShapesGr_iff.mp P.mem_sytpShapesGr with h0' | hs'
    · exact False.elim (hnot0 h0')
    · exact hs'
  have hchoose : Classical.choose hex = s := by
    have hspec := Classical.choose_spec hex
    by_contra hne
    have hdisj := pairwiseDisjoint_stratumVs (r := r) hp
      (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, hsr⟩)) hne
    exact Finset.disjoint_left.mp hdisj hspec.2 hμ
  change rsMatrixElementGr t (Classical.choose hex) (tableauNumberGr hodd hp r P)
    (tableauNumberGr hodd hp r Q)
    (legOffsetToIdempotentEquiv p (r - Classical.choose hex) hodd
      ⟨(μ.colLen 0 - 1) - legMinVs p r (Classical.choose hex), _⟩).1 = _
  generalize_proofs hu_ch
  revert hu_ch; rw [hchoose]; intro _; rfl

theorem rsMapSGr_of_mem_stratumWs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    (hs : 1 ≤ s) (hsr : s + 1 ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s)
    (P Q : SYTpSGr p r μ) :
    rsMapSGr hodd hp t ⟨μ, (P, Q)⟩ =
      rsMatrixElementSGr t s (tableauNumberSGr hodd hp r P) (tableauNumberSGr hodd hp r Q)
        (legOffsetToIdempotentEquiv p (r - s) hodd
          ⟨(μ.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp hs hsr hμ⟩).1 := by
  have hnot0 : μ ∉ stratumW0 p r :=
    Finset.disjoint_right.mp (disjoint_stratumW0_stratumWs hodd hp hs) hμ
  simp only [rsMapSGr, hnot0, ↓reduceDIte]
  let hex : ∃ x ∈ Finset.Icc 1 (r - 1), μ ∈ stratumWs p r x := by
    rcases mem_sytpShapesSGr_iff.mp P.mem_sytpShapesSGr with h0' | hs'
    · exact False.elim (hnot0 h0')
    · exact hs'
  have hchoose : Classical.choose hex = s := by
    have hspec := Classical.choose_spec hex
    by_contra hne
    have hdisj := pairwiseDisjoint_stratumWs (r := r) hp
      (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, by omega⟩)) hne
    exact Finset.disjoint_left.mp hdisj hspec.2 hμ
  change rsMatrixElementSGr t (Classical.choose hex) (tableauNumberSGr hodd hp r P)
    (tableauNumberSGr hodd hp r Q)
    (legOffsetToIdempotentEquiv p (r - Classical.choose hex) hodd
      ⟨(μ.colLen 0 - 1) - legMinWs p r (Classical.choose hex), _⟩).1 = _
  generalize_proofs hu_ch
  revert hu_ch; rw [hchoose]; intro _; rfl

/-- Central-leg specialization (Case (a) and Case (b) Type 1, `Paper2rsl.tex`, lines 417 & 422):
at $k' = (\mathrm{sizeVs}\;p\;r\;s - 1) / 2$, the Remark 1 index vanishes ($l = 0$) and
$h(P_i, P_j) = \tau^{-(i - 1)} g^{p^{r - s}} \tau^* \tau^{j - 1}$. -/
theorem rsMapGr_centralLeg {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (t : (ZMod (p ^ r))ˣ)
    (hs : 1 ≤ s) (hsr : s ≤ r)
    (P Q : SYTpGr p r (hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2))) :
    rsMapGr hodd hp t ⟨hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2), (P, Q)⟩ =
      genTau t ^ (-((tableauNumberGr hodd hp r P - 1 : ℕ) : ℤ)) *
        genG p r ^ (p ^ (r - s)) * tauStar t *
        genTau t ^ (tableauNumberGr hodd hp r Q - 1) := by
  have hp1 : 1 ≤ p := by omega
  have h3 : 1 ≤ p ^ (r - s) := Nat.one_le_pow (r - s) p hp1
  have htwo_mid : 2 * legMinVs p r s + (p ^ (r - s) - 1) = sizeVs p r s - 1 := by
    rw [legMinVs_def, sizeVs_def]
    have h1 : s + 1 ≤ s * p := by nlinarith
    have h2s : 2 * s + 1 < 2 * s * p := by nlinarith
    have h2 : 2 * s + 1 ≤ 2 * s * p := le_of_lt h2s
    have h4 : 1 ≤ sizeVs p r s := by rw [sizeVs_def]; exact Nat.mul_pos h3 (Nat.sub_pos_of_lt h2s)
    rw [← sizeVs_def]
    zify [h1, h2, h3, h4]; rw [sizeVs_def]; push_cast [h2]; ring
  have hpow_odd : Odd (p ^ (r - s)) := Odd.pow hodd
  have hmid_eq : (sizeVs p r s - 1) / 2 = legMinVs p r s + (p ^ (r - s) - 1) / 2 := by
    rcases hpow_odd with ⟨q, hq⟩; rw [← htwo_mid, hq]; omega
  have hmem : hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2) ∈ stratumVs p r s := by
    rw [mem_stratumVs_iff]
    refine ⟨(sizeVs p r s - 1) / 2, ⟨by omega, ?_⟩, rfl⟩
    rw [← legMinVs_add_pow_eq_legMaxVs hp hs]; omega
  have hlt_sz : (sizeVs p r s - 1) / 2 < sizeVs p r s :=
    lt_of_lt_of_le (by rw [← legMinVs_add_pow_eq_legMaxVs hp hs]; omega)
      (legMaxVs_le_sizeVs hp hs)
  rw [rsMapGr_of_mem_stratumVs hodd hp t hs hsr hmem P Q]
  have hu_eq : ((hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2)).colLen 0 - 1) -
      legMinVs p r s = (p ^ (r - s) - 1) / 2 := by
    rw [colLen_hookDiagram_zero hlt_sz]; omega
  have hl0 : (legOffsetToIdempotentEquiv p (r - s) hodd
      ⟨((hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2)).colLen 0 - 1) - legMinVs p r s,
        legOffset_vs_lt hp hs hmem⟩).1 = 0 := by
    have hfin : (⟨((hookDiagram (sizeVs p r s) ((sizeVs p r s - 1) / 2)).colLen 0 - 1) -
        legMinVs p r s, legOffset_vs_lt hp hs hmem⟩ : Fin (p ^ (r - s))) =
        ⟨(p ^ (r - s) - 1) / 2, by omega⟩ := Fin.ext hu_eq
    rw [legOffsetToIdempotentEquiv_apply, hfin]
    exact legOffsetToIdempotentIndex_midpoint p (r - s) hodd
  rw [hl0, rsMatrixElementGr_def]; simp

/-! ### Part 3: Theorems 3.4 & 3.6 — Bijectivity of $h$ and $h'$ -/

private theorem nat_prime_pow_factor {p : ℕ} (hp : p.Prime) :
    ∀ {M : ℕ}, 0 < M → ∃ v c : ℕ, M = p ^ v * c ∧ ¬ (p ∣ c) := by
  intro M hM
  induction M using Nat.strongRecOn with
  | ind M ih =>
      by_cases hdvd : p ∣ M
      · rcases hdvd with ⟨M', rfl⟩
        have hM'_pos : 0 < M' := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hM
        obtain ⟨v, c, rfl, hndvd⟩ := ih M' (lt_mul_of_one_lt_left hM'_pos hp.one_lt) hM'_pos
        exact ⟨v + 1, c, by rw [pow_succ']; ring, hndvd⟩
      · exact ⟨0, M, by simp, hdvd⟩

private theorem genTau_zpow_mod_unitOrder {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (t : (ZMod (p ^ r))ˣ) {a b : ℤ} (hmod : a ≡ b [ZMOD (unitOrder p r : ℤ)]) :
    genTau t ^ a = genTau t ^ b := by
  rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
  have ha : a = b + (unitOrder p r : ℤ) * q := by linarith
  rw [ha, zpow_add, zpow_mul, zpow_natCast, genTau_pow_unitOrder hp hr t, one_zpow, mul_one]

private theorem exists_tauStar_eq_genTau_zpow {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    ∃ s₀ : ℤ, tauStar t = genTau t ^ s₀ := by
  have hp3 : 3 ≤ p := by rcases hodd with ⟨q, hq⟩; have := hp.two_le; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdvd : p ∣ p ^ r := dvd_pow_self p (by omega)
  have ht_mod_ne : ZMod.unitsMap hdvd t⁻¹ ≠ 1 := by
    intro h1
    have ht1 : ZMod.unitsMap hdvd t = 1 := inv_eq_one.mp h1
    have hcard_p : Fintype.card (ZMod p)ˣ = p - 1 := by
      have hc := card_units_zmod_prime_pow hp (r := 1) le_rfl
      rw [Nat.card_eq_fintype_card, unitOrder_def] at hc; simpa using hc
    obtain ⟨v, hv⟩ : ∃ v : (ZMod p)ˣ, v ≠ 1 := Fintype.exists_ne_of_one_lt_card (by omega) 1
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hdvd v
    rcases Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht u) with ⟨z, rfl⟩
    rw [map_zpow, ht1, one_zpow] at hv; exact hv rfl
  let w : ZMod (p ^ r) := 1 - ((t⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
  have hw_unit : IsUnit w := by
    have hcast_ne : ZMod.castHom hdvd (ZMod p) w ≠ 0 := by
      change ZMod.castHom hdvd (ZMod p) (1 - ((t⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) ≠ 0
      rw [map_sub, map_one, sub_ne_zero]
      intro hcast; apply ht_mod_ne; ext
      rw [Units.val_one, ZMod.unitsMap_def]; exact hcast.symm
    have hndvd : ¬ (p ∣ w.val) := by
      intro hd; apply hcast_ne
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      rw [map_natCast, (ZMod.natCast_eq_zero_iff w.val p).mpr hd]
    have hunit_cast : IsUnit ((w.val : ℕ) : ZMod (p ^ r)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hndvd
    rwa [ZMod.natCast_zmod_val] at hunit_cast
  have hcomm := congrArg (fun x : GroupGr p r ↦ x.left.toAdd) (commute_tauStar_genTau_zpow t 1).eq
  rw [zpow_one] at hcomm
  simp only [SemidirectProduct.mul_left, left_genTau, right_genTau, map_one, mul_one, one_mul,
    TauCeti.affineAction_apply_toAdd] at hcomm
  have hw_mul : w * (tauStar t).left.toAdd = 0 := by
    dsimp [w]; rw [sub_mul, one_mul, ← hcomm, sub_self]
  rcases hw_unit with ⟨uw, huw⟩
  have hleft_zero : (tauStar t).left.toAdd = 0 := by
    have hmul := congrArg ((uw⁻¹ : ZMod (p ^ r)) * ·) hw_mul
    simpa [← huw, ← mul_assoc] using hmul
  rcases Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht (tauStar t).right⁻¹) with ⟨s₀, hs₀⟩
  refine ⟨s₀, ?_⟩
  have hts : t⁻¹ ^ s₀ = (tauStar t).right := by
    calc t⁻¹ ^ s₀ = (t ^ s₀)⁻¹ := by simp
      _ = ((tauStar t).right⁻¹)⁻¹ := by rw [hs₀]
      _ = (tauStar t).right := inv_inv _
  rw [genTau_zpow, hts]
  ext
  · exact hleft_zero
  · rfl

/-- Shared algebraic surjectivity step for Theorems 3.4 and 3.6 (`Paper2rsl.tex`, lines 439–443
and 564–568): for $1 \le s \le r$ and $p \nmid c$, every element $g^{p^{r - s} c} \tau^k \in G_r$
equals `rsMatrixElementGr t s i j l` for suitable $1 \le i, j \le p^{s - 1}(p - 1)$ and
$0 \le l < p^{r - s}$. -/
private theorem exists_rsMatrixElementGr_eq {p r s : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r)
    {c : ℕ} (hndvd : ¬ (p ∣ c)) (k : ℤ) :
    ∃ i j l : ℕ, 1 ≤ i ∧ i ≤ p ^ (s - 1) * (p - 1) ∧
      1 ≤ j ∧ j ≤ p ^ (s - 1) * (p - 1) ∧ l < p ^ (r - s) ∧
      rsMatrixElementGr t s i j l = genG p r ^ (p ^ (r - s) * c) * genTau t ^ k := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let ds := p ^ (s - 1) * (p - 1)
  have hds_pos : 0 < ds := Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hds_ne : (ds : ℤ) ≠ 0 := by omega
  have hord_eq : p ^ (r - s) * ds = unitOrder p r := by
    have hexp : (r - s) + (s - 1) = r - 1 := by omega
    dsimp [ds]; rw [unitOrder_def, ← mul_assoc, ← pow_add, hexp]
  have hord_pos : 0 < unitOrder p r := by
    rw [← hord_eq]; exact Nat.mul_pos (pow_pos hp.pos _) hds_pos
  have hord_ne : (unitOrder p r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
  have hord_pos_z : (0 : ℤ) < (unitOrder p r : ℤ) := Int.natCast_pos.mpr hord_pos
  have hcop : Nat.Coprime c (p ^ r) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right r
  let uc : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime c hcop
  rcases Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht uc) with ⟨z, hz⟩
  let i' : ℕ := (z % (ds : ℤ)).toNat
  have hi'_lt : i' < ds := by
    have hnonneg := Int.emod_nonneg z hds_ne
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < (ds : ℤ))
    omega
  have hti_eq : (((p ^ (r - s) : ℕ) : ZMod (p ^ r)) *
      ((t ^ (i' : ℤ) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) =
      ((p ^ (r - s) * c : ℕ) : ZMod (p ^ r)) := by
    let proj : (ZMod (p ^ r))ˣ →* (ZMod (p ^ s))ˣ :=
      Units.map (ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s))).toMonoidHom
    have hcard_us : Fintype.card (ZMod (p ^ s))ˣ = ds := by
      rw [← Nat.card_eq_fintype_card, card_units_zmod_prime_pow hp hs, unitOrder_def]
    have hproj_ds : proj t ^ ds = 1 := by rw [← hcard_us, pow_card_eq_one]
    have hz_decomp : z = (ds : ℤ) * (z / (ds : ℤ)) + (i' : ℤ) := by
      have hi'_cast : (i' : ℤ) = z % (ds : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hds_ne)
      rw [hi'_cast]; exact (Int.mul_ediv_add_emod z ds).symm
    have hproj_eq : proj (t ^ (i' : ℤ)) = proj (t ^ z) := by
      rw [map_zpow, map_zpow, hz_decomp, zpow_add, zpow_mul, zpow_natCast (proj t) ds, hproj_ds,
        one_zpow, one_mul]
    let a := ((t ^ (i' : ℤ) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val
    let b := ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val
    have hab_cast : (a : ZMod (p ^ s)) = (b : ZMod (p ^ s)) := by
      have hval := congrArg (fun u : (ZMod (p ^ s))ˣ ↦ (u : ZMod (p ^ s))) hproj_eq
      dsimp [proj, a, b] at hval ⊢
      have ha_eq : ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s))
          ((t ^ (i' : ℤ) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = (a : ZMod (p ^ s)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val ((t ^ (i' : ℤ) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))]
        exact map_natCast _ _
      have hb_eq : ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s))
          ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = (b : ZMod (p ^ s)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))]
        exact map_natCast _ _
      rwa [← ha_eq, ← hb_eq]
    have hmodeq : a ≡ b [MOD p ^ s] := (ZMod.natCast_eq_natCast_iff a b (p ^ s)).mp hab_cast
    have hmul_modeq : p ^ (r - s) * a ≡ p ^ (r - s) * b [MOD p ^ r] := by
      have hexp : p ^ (r - s) * p ^ s = p ^ r := by rw [← pow_add, Nat.sub_add_cancel hsr]
      rw [← hexp]; exact Nat.ModEq.mul_left' (p ^ (r - s)) hmodeq
    have hmod_pr : ((p ^ (r - s) * a : ℕ) : ZMod (p ^ r)) =
        ((p ^ (r - s) * b : ℕ) : ZMod (p ^ r)) :=
      (ZMod.natCast_eq_natCast_iff _ _ (p ^ r)).mpr hmul_modeq
    rw [Nat.cast_mul, Nat.cast_mul] at hmod_pr
    dsimp [a, b] at hmod_pr
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod_pr
    rw [hmod_pr, hz, ZMod.coe_unitOfCoprime, Nat.cast_mul]
  obtain ⟨s₀, hs₀⟩ := exists_tauStar_eq_genTau_zpow hp hodd hr ht
  let wZ : ℤ := (k + (i' : ℤ) - s₀) % (unitOrder p r : ℤ)
  let w : ℕ := wZ.toNat
  have hw_lt : w < p ^ (r - s) * ds := by
    have hnonneg := Int.emod_nonneg (k + (i' : ℤ) - s₀) hord_ne
    have hlt := Int.emod_lt_of_pos (k + (i' : ℤ) - s₀) hord_pos_z
    rw [hord_eq]; omega
  let j' := w % ds
  let l := w / ds
  have hj'_lt : j' < ds := Nat.mod_lt w hds_pos
  have hl_lt : l < p ^ (r - s) := by
    apply Nat.div_lt_of_lt_mul; simpa [mul_comm] using hw_lt
  refine ⟨i' + 1, j' + 1, l, by omega, by omega, by omega, by omega, hl_lt, ?_⟩
  rw [rsMatrixElementGr_def, Nat.add_sub_cancel, Nat.add_sub_cancel, hs₀]
  have hexp_combine :
      genTau t ^ s₀ * genTau t ^ j' * genTau t ^ (l * ds) =
        genTau t ^ (i' : ℤ) * genTau t ^ k := by
    have hw_eq : j' + l * ds = w := by have := Nat.div_add_mod w ds; dsimp [j', l]; linarith
    rw [← zpow_natCast (genTau t) j', ← zpow_natCast (genTau t) (l * ds),
      ← zpow_add, ← zpow_add, ← zpow_add]
    apply genTau_zpow_mod_unitOrder hp hr t
    have hnonneg := Int.emod_nonneg (k + (i' : ℤ) - s₀) hord_ne
    have hw_cast : ((j' : ℤ) + ((l * ds : ℕ) : ℤ)) = wZ := by
      have h1 : (j' : ℤ) + ((l * ds : ℕ) : ℤ) = (w : ℤ) := by exact_mod_cast hw_eq
      rw [h1]; exact Int.toNat_of_nonneg hnonneg
    have hassoc : s₀ + (j' : ℤ) + ((l * ds : ℕ) : ℤ) =
        s₀ + ((j' : ℤ) + ((l * ds : ℕ) : ℤ)) := by ring
    rw [hassoc, hw_cast]
    have hmod_w : wZ ≡ k + (i' : ℤ) - s₀ [ZMOD (unitOrder p r : ℤ)] := Int.mod_modEq _ _
    have hadd := hmod_w.add_left s₀
    have hrhs : s₀ + (k + (i' : ℤ) - s₀) = (i' : ℤ) + k := by ring
    rwa [hrhs] at hadd
  have hmul_reassoc :
      genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s)) * genTau t ^ s₀ *
        genTau t ^ j' * genTau t ^ (l * ds) =
      (genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s)) * genTau t ^ (i' : ℤ)) *
        genTau t ^ k := by
    calc genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s)) * genTau t ^ s₀ *
          genTau t ^ j' * genTau t ^ (l * ds)
        = (genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s))) *
            (genTau t ^ s₀ * genTau t ^ j' * genTau t ^ (l * ds)) := by group
      _ = (genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s))) *
            (genTau t ^ (i' : ℤ) * genTau t ^ k) := by rw [hexp_combine]
      _ = (genTau t ^ (-(i' : ℤ)) * genG p r ^ (p ^ (r - s)) * genTau t ^ (i' : ℤ)) *
            genTau t ^ k := by group
  rw [hmul_reassoc, genTau_zpow_conj_genG_pow]
  congr 1
  rw [mul_comm (((t ^ (i' : ℤ) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))), hti_eq, genG_pow]

private noncomputable def matrixShapeGr {p r : ℕ} (hodd : Odd p) (s : ℕ) {l : ℕ}
    (hl : l < p ^ (r - s)) : YoungDiagram :=
  hookDiagram (sizeVs p r s)
    (legMinVs p r s + ((legOffsetToIdempotentEquiv p (r - s) hodd).symm ⟨l, hl⟩).1)

private noncomputable def matrixShapeSGr {p r : ℕ} (hodd : Odd p) (s : ℕ) {l : ℕ}
    (hl : l < p ^ (r - s)) : YoungDiagram :=
  hookDiagram (sizeWs p r s)
    (legMinWs p r s + ((legOffsetToIdempotentEquiv p (r - s) hodd).symm ⟨l, hl⟩).1)

private theorem exists_pair_rsMapGr_eq {p r s : ℕ} (hodd : Odd p) (hp3 : 3 ≤ p)
    (t : (ZMod (p ^ r))ˣ) (hs : 1 ≤ s) (hsr : s ≤ r) {i j l : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p ^ (s - 1) * (p - 1))
    (hj1 : 1 ≤ j) (hj2 : j ≤ p ^ (s - 1) * (p - 1)) (hl : l < p ^ (r - s)) :
    ∃ P Q : SYTpGr p r (matrixShapeGr hodd s hl),
      tableauNumberGr hodd hp3 r P = i ∧
      tableauNumberGr hodd hp3 r Q = j ∧
      rsMapGr hodd hp3 t ⟨matrixShapeGr hodd s hl, (P, Q)⟩ = rsMatrixElementGr t s i j l := by
  let u := (legOffsetToIdempotentEquiv p (r - s) hodd).symm ⟨l, hl⟩
  let μ := matrixShapeGr (p := p) (r := r) hodd s hl
  have hμ_vs : μ ∈ stratumVs p r s := by
    rw [mem_stratumVs_iff]
    refine ⟨legMinVs p r s + u.1, ⟨Nat.le_add_right _ _, ?_⟩, rfl⟩
    rw [← legMinVs_add_pow_eq_legMaxVs hp3 hs]; exact Nat.add_lt_add_left u.2 _
  have hμ_sh : μ ∈ sytpShapesGr p r :=
    mem_sytpShapesGr_iff.mpr (Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs, hsr⟩, hμ_vs⟩)
  have hdim : irrepDimGr p r μ = p ^ (s - 1) * (p - 1) :=
    irrepDimGr_of_mem_stratumVs hodd hp3 hs hsr hμ_vs
  obtain ⟨P, hP⟩ := exists_tableauNumberGr_eq hodd hp3 r hμ_sh hi1 (hdim ▸ hi2)
  obtain ⟨Q, hQ⟩ := exists_tableauNumberGr_eq hodd hp3 r hμ_sh hj1 (hdim ▸ hj2)
  refine ⟨P, Q, hP, hQ, ?_⟩
  rw [rsMapGr_of_mem_stratumVs hodd hp3 t hs hsr hμ_vs P Q, hP, hQ]
  have hlt_sz : legMinVs p r s + u.1 < sizeVs p r s := by
    have hle := legMaxVs_le_sizeVs (p := p) (r := r) (s := s) hp3 hs
    rw [← legMinVs_add_pow_eq_legMaxVs hp3 hs] at hle; have := u.2; omega
  have hu_col : (μ.colLen 0 - 1) - legMinVs p r s = u.1 := by
    dsimp [μ, matrixShapeGr]; rw [colLen_hookDiagram_zero hlt_sz]; omega
  have hl_eq : (legOffsetToIdempotentEquiv p (r - s) hodd
      ⟨(μ.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp3 hs hμ_vs⟩).1 = l := by
    have hfin : (⟨(μ.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp3 hs hμ_vs⟩ :
        Fin (p ^ (r - s))) = u := Fin.ext hu_col
    rw [hfin]; simp [u]
  rw [hl_eq]

private theorem exists_pair_rsMapSGr_eq {p r s : ℕ} (hodd : Odd p) (hp3 : 3 ≤ p)
    (t : (ZMod (p ^ r))ˣ) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) {i j l : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p ^ (s - 1) * (p - 1))
    (hj1 : 1 ≤ j) (hj2 : j ≤ p ^ (s - 1) * (p - 1)) (hl : l < p ^ (r - s)) :
    ∃ P Q : SYTpSGr p r (matrixShapeSGr hodd s hl),
      tableauNumberSGr hodd hp3 r P = i ∧
      tableauNumberSGr hodd hp3 r Q = j ∧
      rsMapSGr hodd hp3 t ⟨matrixShapeSGr hodd s hl, (P, Q)⟩ = rsMatrixElementSGr t s i j l := by
  let u := (legOffsetToIdempotentEquiv p (r - s) hodd).symm ⟨l, hl⟩
  let μ := matrixShapeSGr (p := p) (r := r) hodd s hl
  have hμ_ws : μ ∈ stratumWs p r s := by
    rw [mem_stratumWs_iff]
    refine ⟨legMinWs p r s + u.1, ⟨Nat.le_add_right _ _, ?_⟩, rfl⟩
    rw [← legMinWs_add_pow_eq_legMaxWs hp3 hs hsr]; exact Nat.add_lt_add_left u.2 _
  have hμ_sh : μ ∈ sytpShapesSGr p r :=
    mem_sytpShapesSGr_iff.mpr (Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs, by omega⟩, hμ_ws⟩)
  have hdim : irrepDimSGr p r μ = p ^ (s - 1) * (p - 1) :=
    irrepDimSGr_of_mem_stratumWs hodd hp3 hs hsr hμ_ws
  obtain ⟨P, hP⟩ := exists_tableauNumberSGr_eq hodd hp3 r hμ_sh hi1 (hdim ▸ hi2)
  obtain ⟨Q, hQ⟩ := exists_tableauNumberSGr_eq hodd hp3 r hμ_sh hj1 (hdim ▸ hj2)
  refine ⟨P, Q, hP, hQ, ?_⟩
  rw [rsMapSGr_of_mem_stratumWs hodd hp3 t hs hsr hμ_ws P Q, hP, hQ]
  have hlt_sz : legMinWs p r s + u.1 < sizeWs p r s := by
    have hle := legMaxWs_le_sizeWs (p := p) (r := r) (s := s) hp3 hs
    rw [← legMinWs_add_pow_eq_legMaxWs hp3 hs hsr] at hle; have := u.2; omega
  have hu_col : (μ.colLen 0 - 1) - legMinWs p r s = u.1 := by
    dsimp [μ, matrixShapeSGr]; rw [colLen_hookDiagram_zero hlt_sz]; omega
  have hl_eq : (legOffsetToIdempotentEquiv p (r - s) hodd
      ⟨(μ.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp3 hs hsr hμ_ws⟩).1 = l := by
    have hfin : (⟨(μ.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp3 hs hsr hμ_ws⟩ :
        Fin (p ^ (r - s))) = u := Fin.ext hu_col
    rw [hfin]; simp [u]
  rw [hl_eq]

/-- **Theorem 3.4** (`Paper2rsl.tex`, lines 435–446): the map $h$ (`rsMapGr`) is a bijection
between same-shape pairs of standard $p$-Young tableaux at level $r$ and elements of $G_r$. -/
theorem rsMapGr_bijective {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    Function.Bijective (rsMapGr hodd (hp.two_le.lt_or_eq.resolve_right (by
      rintro rfl; rcases hodd with ⟨q, hq⟩; omega)) t) := by
  have hp3 : 3 ≤ p := by rcases hodd with ⟨q, hq⟩; have := hp.two_le; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let _ : Fintype (SYTpPairGr p r) := fintypeSYTpPairGr hodd hp3 r
  have hcard : Fintype.card (SYTpPairGr p r) = Fintype.card (GroupGr p r) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_sytpPairGr hodd hp3 r, card_groupGr hp hr]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, hcard⟩
  intro x
  rcases Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht x.right⁻¹) with ⟨k, hk⟩
  let M := x.left.toAdd.val
  have hx_decomp : x = genG p r ^ M * genTau t ^ k := by
    have htk : t⁻¹ ^ k = x.right := by
      calc t⁻¹ ^ k = (t ^ k)⁻¹ := by simp
        _ = (x.right⁻¹)⁻¹ := by rw [hk]
        _ = x.right := inv_inv x.right
    rw [genG_pow, genTau_zpow, htk, ZMod.natCast_zmod_val]
    ext <;> simp
  by_cases hM : M = 0
  · rw [hM, pow_zero, one_mul] at hx_decomp
    have hord_pos : 0 < unitOrder p r := by
      rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
    have hord_ne : (unitOrder p r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
    let k' := ((k - 1) % (unitOrder p r : ℤ)).toNat
    have hk'_lt : k' < sizeV0 p r := by
      rw [sizeV0_def]
      have hnonneg := Int.emod_nonneg (k - 1) hord_ne
      have hlt := Int.emod_lt_of_pos (k - 1) (Int.natCast_pos.mpr hord_pos)
      omega
    have hmem0 : hookDiagram (sizeV0 p r) k' ∈ stratumV0 p r :=
      mem_stratumV0_iff.mpr ⟨k', hk'_lt, rfl⟩
    let T0 := sytpGrOfMemStratumV0 hmem0
    refine ⟨⟨hookDiagram (sizeV0 p r) k', (T0, T0)⟩, ?_⟩
    rw [rsMapGr_of_mem_stratumV0 hodd hp3 t hk'_lt T0 T0, hx_decomp, ← zpow_natCast]
    apply genTau_zpow_mod_unitOrder hp hr t
    have hk'_cast : (k' : ℤ) = (k - 1) % (unitOrder p r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (k - 1) hord_ne)
    have hmod : (k' : ℤ) ≡ k - 1 [ZMOD (unitOrder p r : ℤ)] := by
      rw [hk'_cast]; exact Int.mod_modEq _ _
    simpa using hmod.add_right 1
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hM_lt : M < p ^ r := x.left.toAdd.val_lt
    obtain ⟨v, c, hMc, hndvd⟩ := nat_prime_pow_factor hp hM_pos
    have hc_pos : 1 ≤ c := by
      by_contra hc0; simp [Nat.eq_zero_of_not_pos hc0] at hMc; omega
    have hv_lt : v < r := by
      by_contra hvr
      have hle : p ^ r ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
      nlinarith
    let s := r - v
    have hs1 : 1 ≤ s := by omega
    have hsr : s ≤ r := by omega
    have hrs : r - s = v := by omega
    rw [← hrs] at hMc
    obtain ⟨i, j, l, hi1, hi2, hj1, hj2, hl_lt, hmat⟩ :=
      exists_rsMatrixElementGr_eq hp hodd hr hs1 hsr ht hndvd k
    obtain ⟨P, Q, _, _, hmap⟩ :=
      exists_pair_rsMapGr_eq hodd hp3 t hs1 hsr hi1 hi2 hj1 hj2 hl_lt
    exact ⟨⟨matrixShapeGr hodd s hl_lt, (P, Q)⟩,
      by rw [hmap, hmat, ← hMc, ← hx_decomp]⟩

/-- Robinson-Schensted equivalence `SYTpPairGr p r ≃ GroupGr p r` packaged from Theorem 3.4. -/
noncomputable def rsEquivGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    SYTpPairGr p r ≃ GroupGr p r :=
  Equiv.ofBijective _ (rsMapGr_bijective hp hodd hr ht)

@[simp]
theorem rsEquivGr_apply {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (pair : SYTpPairGr p r) :
    rsEquivGr hp hodd hr ht pair =
      rsMapGr hodd (hp.two_le.lt_or_eq.resolve_right (by
        rintro rfl; rcases hodd with ⟨q, hq⟩; omega)) t pair := by rfl

/-- **Theorem 3.6** (`Paper2rsl.tex`, lines 560–571): the map $h'$ (`rsMapSGr`) is a bijection
between same-shape pairs of standard $p$-Young tableaux at level $r$ and elements of $SG_r$. -/
theorem rsMapSGr_bijective {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    Function.Bijective (rsMapSGr hodd (hp.two_le.lt_or_eq.resolve_right (by
      rintro rfl; rcases hodd with ⟨q, hq⟩; omega)) t) := by
  have hp3 : 3 ≤ p := by rcases hodd with ⟨q, hq⟩; have := hp.two_le; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let _ : Fintype (SYTpPairSGr p r) := fintypeSYTpPairSGr hodd hp3 r
  have hcard : Fintype.card (SYTpPairSGr p r) = Fintype.card (GroupSGr p r) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_sytpPairSGr hodd hp3 r, card_groupSGr hp hr]
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, hcard⟩
  intro x
  rcases Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht x.1.right⁻¹) with ⟨k, hk⟩
  let M := x.1.left.toAdd.val
  have hx_decomp : x.1 = genG p r ^ M * genTau t ^ k := by
    have htk : t⁻¹ ^ k = x.1.right := by
      calc t⁻¹ ^ k = (t ^ k)⁻¹ := by simp
        _ = (x.1.right⁻¹)⁻¹ := by rw [hk]
        _ = x.1.right := inv_inv x.1.right
    rw [genG_pow, genTau_zpow, htk, ZMod.natCast_zmod_val]
    ext <;> simp
  have hp_dvd_M : p ∣ M := by
    rcases (mem_subgroupSGr_iff x.1).mp x.2 with ⟨c, hc⟩
    have hval : M = (p * c.val) % (p ^ r) := by
      dsimp [M]; rw [← hc, ZMod.val_mul]; simp
    rw [hval]
    exact (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr (dvd_mul_right p _)
  by_cases hM : M = 0
  · rw [hM, pow_zero, one_mul] at hx_decomp
    have hord_pos : 0 < unitOrder p r := by
      rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
    have hord_ne : (unitOrder p r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
    let k' := ((k - 1) % (unitOrder p r : ℤ)).toNat
    have hk'_lt : k' < sizeV0 p r := by
      rw [sizeV0_def]
      have hnonneg := Int.emod_nonneg (k - 1) hord_ne
      have hlt := Int.emod_lt_of_pos (k - 1) (Int.natCast_pos.mpr hord_pos)
      omega
    have hmem0 : hookDiagram (sizeV0 p r) k' ∈ stratumW0 p r := by
      rw [stratumW0_eq_stratumV0, mem_stratumV0_iff]; exact ⟨k', hk'_lt, rfl⟩
    let T0 := sytpSGrOfMemStratumW0 hmem0
    refine ⟨⟨hookDiagram (sizeV0 p r) k', (T0, T0)⟩, Subtype.ext ?_⟩
    rw [rsMapSGr_of_mem_stratumW0 hodd hp3 t hk'_lt T0 T0, Subgroup.coe_pow, coe_genTauSG,
      hx_decomp, ← zpow_natCast]
    apply genTau_zpow_mod_unitOrder hp hr t
    have hk'_cast : (k' : ℤ) = (k - 1) % (unitOrder p r : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (k - 1) hord_ne)
    have hmod : (k' : ℤ) ≡ k - 1 [ZMOD (unitOrder p r : ℤ)] := by
      rw [hk'_cast]; exact Int.mod_modEq _ _
    simpa using hmod.add_right 1
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hM_lt : M < p ^ r := x.1.left.toAdd.val_lt
    obtain ⟨v, c, hMc, hndvd⟩ := nat_prime_pow_factor hp hM_pos
    have hv_pos : 1 ≤ v := by
      by_contra hv0
      have hv_eq : v = 0 := by omega
      rw [hv_eq, pow_zero, one_mul] at hMc
      rw [← hMc] at hndvd
      exact hndvd hp_dvd_M
    have hc_pos : 1 ≤ c := by
      by_contra hc0; rw [Nat.eq_zero_of_not_pos hc0, mul_zero] at hMc; omega
    have hv_lt : v < r := by
      by_contra hvr
      have hle : p ^ r ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
      nlinarith
    let s := r - v
    have hs1 : 1 ≤ s := by omega
    have hsr1 : s + 1 ≤ r := by omega
    have hrs : r - s = v := by omega
    rw [← hrs] at hMc
    obtain ⟨i, j, l, hi1, hi2, hj1, hj2, hl_lt, hmat⟩ :=
      exists_rsMatrixElementGr_eq hp hodd hr hs1 (by omega) ht hndvd k
    obtain ⟨P, Q, _, _, hmap⟩ :=
      exists_pair_rsMapSGr_eq hodd hp3 t hs1 hsr1 hi1 hi2 hj1 hj2 hl_lt
    refine ⟨⟨matrixShapeSGr hodd s hl_lt, (P, Q)⟩, Subtype.ext ?_⟩
    rw [hmap, coe_rsMatrixElementSGr t hsr1, hmat, ← hMc, ← hx_decomp]

/-- Robinson-Schensted equivalence `SYTpPairSGr p r ≃ GroupSGr p r` packaged from Theorem 3.6. -/
noncomputable def rsEquivSGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    SYTpPairSGr p r ≃ GroupSGr p r :=
  Equiv.ofBijective _ (rsMapSGr_bijective hp hodd hr ht)

@[simp]
theorem rsEquivSGr_apply {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (pair : SYTpPairSGr p r) :
    rsEquivSGr hp hodd hr ht pair =
      rsMapSGr hodd (hp.two_le.lt_or_eq.resolve_right (by
        rintro rfl; rcases hodd with ⟨q, hq⟩; omega)) t pair := by rfl

/-! ### Part 4: Example 3.5 Group Images, Example 3.7 Matrix, & Infinite-Union Counterexample -/

/-- Canonical unit generator $t = 2 \in (\mathbb{Z}/27\mathbb{Z})^\times$ of order $18$ used in
Examples 3.5 and 3.7 (`p = 3, r = 3`). -/
def unitGen2Mod27 : (ZMod (3 ^ 3))ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 27) (14 : ZMod 27) (by decide)

/-- Concrete verification of Example 3.5 group images (`Paper2rsl.tex`, lines 411, 464, 480, 511,
543): for $p = 3, r = 3, t = 2$ and $\lambda(11, 5) \in V^3_3$, the half-turn power is
$\tau^{\varphi(27)/2} = \tau^9$ and $h$ maps $(P_1, P_1) \mapsto g\tau^*$,
$(P_2, P_2) \mapsto g^2\tau^*$, $(P_3, P_3) \mapsto g^4\tau^*$, $(P_4, P_4) \mapsto g^8\tau^*$,
$(P_{10}, P_{10}) \mapsto g^{26}\tau^*$, and $(P_{18}, P_{18}) \mapsto g^{14}\tau^*$. -/
theorem example_3_5_group_images :
    let hodd : Odd 3 := Nat.odd_iff.mpr (by decide)
    let hp : 3 ≤ 3 := le_rfl
    let t := unitGen2Mod27
    let g := genG 3 3
    let τ := genTau t
    let μ := hookDiagram 11 5
    let P1 := example35Tableau 0 1 1
    let P2 := example35Tableau 0 2 1
    let P3 := example35Tableau 0 0 1
    let P4 := example35Tableau 0 1 2
    let P10 := example35Tableau 1 1 1
    let P18 := example35Tableau 1 0 0
    τ ^ (unitOrder 3 3 / 2) = τ ^ 9 ∧
    rsMapGr hodd hp t ⟨μ, (P1, P1)⟩ = g * tauStar t ∧
    rsMapGr hodd hp t ⟨μ, (P2, P2)⟩ = g ^ 2 * tauStar t ∧
    rsMapGr hodd hp t ⟨μ, (P3, P3)⟩ = g ^ 4 * tauStar t ∧
    rsMapGr hodd hp t ⟨μ, (P4, P4)⟩ = g ^ 8 * tauStar t ∧
    rsMapGr hodd hp t ⟨μ, (P10, P10)⟩ = g ^ 26 * tauStar t ∧
    rsMapGr hodd hp t ⟨μ, (P18, P18)⟩ = g ^ 14 * tauStar t := by
  intro hodd hp t g τ μ P1 P2 P3 P4 P10 P18
  have hnums := example_3_5_tableau_numbers_and_rows
  have hdiag : ∀ (P : SYTpGr 3 3 μ) (i : ℕ),
      tableauNumberGr hodd hp 3 P = i →
        rsMapGr hodd hp t ⟨μ, (P, P)⟩ =
          SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod 27) ^ (i - 1))) * tauStar t := by
    intro P i hi
    have hsz : sizeVs 3 3 3 = 11 := by rw [sizeVs_def]; decide
    have hmid : (sizeVs 3 3 3 - 1) / 2 = 5 := by rw [hsz]
    have hμ_eq : μ = hookDiagram (sizeVs 3 3 3) ((sizeVs 3 3 3 - 1) / 2) := by
      dsimp [μ]; rw [hmid, hsz]
    have hcomm : tauStar t * genTau t ^ (i - 1) = genTau t ^ ((i - 1 : ℕ) : ℤ) * tauStar t := by
      rw [← zpow_natCast, (commute_tauStar_genTau_zpow t ((i - 1 : ℕ) : ℤ)).eq]
    have hmap : rsMapGr hodd hp t ⟨μ, (P, P)⟩ =
        genTau t ^ (-((i - 1 : ℕ) : ℤ)) * genG 3 3 ^ 1 * tauStar t * genTau t ^ (i - 1) := by
      revert P; rw [hμ_eq]; intro P hi'
      simpa [hi'] using rsMapGr_centralLeg hodd hp t (by decide) le_rfl P P
    rw [hmap, mul_assoc _ (tauStar t), hcomm, ← mul_assoc, genTau_zpow_conj_genG_pow]
    congr 1
    have ht_pow : (((t ^ ((i - 1 : ℕ) : ℤ) : (ZMod 27)ˣ) : ZMod 27)) * ((1 : ℕ) : ZMod 27) =
        (2 : ZMod 27) ^ (i - 1) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]; simp [t, unitGen2Mod27]
    rw [ht_pow]
  have hu : unitOrder 3 3 / 2 = 9 := by rw [unitOrder_def]; decide
  refine ⟨by rw [hu], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdiag P1 1 hnums.1]; congr 1; dsimp [g]; rw [← pow_one (genG 3 3), genG_pow]; decide
  · rw [hdiag P2 2 hnums.2.1]; congr 1; dsimp [g]; rw [genG_pow]; decide
  · rw [hdiag P3 3 hnums.2.2.1]; congr 1; dsimp [g]; rw [genG_pow]; decide
  · rw [hdiag P4 4 hnums.2.2.2.1]; congr 1; dsimp [g]; rw [genG_pow]; decide
  · rw [hdiag P10 10 hnums.2.2.2.2.1]; congr 1; dsimp [g]; rw [genG_pow]; decide
  · rw [hdiag P18 18 hnums.2.2.2.2.2.1]; congr 1; dsimp [g]; rw [genG_pow]; decide

/-- Concrete verification of Example 3.7 (`Paper2rsl.tex`, lines 576–579): for $p = 3, r = 3,
s = 1, t = 2$ at the central shape $\lambda(15, 7) \in W^3_1$ ($u = 4, l = 0$), the four
matrix-unit entries coerce to $g^9\tau^*, g^9\tau^*\tau, g^{18}\tau^*\tau^{17}, g^{18}\tau^*$
(where $\tau^9\tau = \tau^{10}$ and $\tau^9\tau^{17} = \tau^8$). -/
theorem example_3_7_central_matrix :
    let hodd : Odd 3 := Nat.odd_iff.mpr (by decide)
    let t := unitGen2Mod27
    let g := genG 3 3
    let τ := genTau t
    (legOffsetToIdempotentEquiv 3 2 hodd ⟨(3 ^ 2 - 1) / 2, by decide⟩).1 = 0 ∧
    (rsMatrixElementSGr t 1 1 1 0 : GroupGr 3 3) = g ^ 9 * tauStar t ∧
    (rsMatrixElementSGr t 1 1 2 0 : GroupGr 3 3) = g ^ 9 * tauStar t * τ ∧
    (rsMatrixElementSGr t 1 2 1 0 : GroupGr 3 3) = g ^ 18 * tauStar t * τ ^ 17 ∧
    (rsMatrixElementSGr t 1 2 2 0 : GroupGr 3 3) = g ^ 18 * tauStar t ∧
    τ ^ 9 * τ = τ ^ 10 ∧ τ ^ 9 * τ ^ 17 = τ ^ 8 := by
  intro hodd t g τ
  have hconj : τ ^ (-(1 : ℤ)) * g ^ 9 * τ ^ (1 : ℤ) = g ^ 18 := by
    dsimp [g, τ]; rw [genTau_zpow_conj_genG_pow, genG_pow]; decide
  have hinv17 : τ ^ (-(1 : ℤ)) = τ ^ 17 := by dsimp [τ]; rw [genTau_zpow, genTau_pow]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [legOffsetToIdempotentEquiv_apply]
    exact legOffsetToIdempotentIndex_midpoint 3 2 hodd
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]; simp [g]
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]; simp [g, τ]
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]
    simp only [Nat.reduceSub, Nat.cast_one, zero_mul, pow_zero, mul_one]
    have hre : τ ^ (-(1 : ℤ)) * g ^ 9 * tauStar t =
        (τ ^ (-(1 : ℤ)) * g ^ 9 * τ ^ (1 : ℤ)) * (τ ^ (-(1 : ℤ)) * tauStar t) := by group
    have hc := (commute_tauStar_genTau_zpow t (-1)).eq.symm
    change τ ^ (-(1 : ℤ)) * g ^ 9 * tauStar t = g ^ 18 * tauStar t * τ ^ 17
    rw [hre, hconj, hc, hinv17, mul_assoc]
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]
    simp only [Nat.reduceSub, Nat.cast_one, pow_one, zero_mul, pow_zero, mul_one]
    have hc : tauStar t * τ = τ ^ (1 : ℤ) * tauStar t := by
      simpa using (commute_tauStar_genTau_zpow t 1).eq
    change τ ^ (-(1 : ℤ)) * g ^ 9 * tauStar t * τ = g ^ 18 * tauStar t
    rw [mul_assoc _ (tauStar t) τ, hc, ← mul_assoc, hconj]
  · rw [← pow_succ]
  · dsimp [τ]; rw [← pow_add, genTau_pow, genTau_pow]; decide

/-- Concrete verification of Example 3.7 (`Paper2rsl.tex`, lines 592–596) at $k = 3, l = 7$:
the true $(2, 1)$ entry from Theorem 2.6 is $g^{18}\tau^4$ (not the printed $g^{18}\tau^6$). -/
theorem example_3_7_k3_l7_matrix :
    let hodd : Odd 3 := Nat.odd_iff.mpr (by decide)
    let t := unitGen2Mod27
    let g := genG 3 3
    let τ := genTau t
    (legOffsetToIdempotentEquiv 3 2 hodd ⟨0, by decide⟩).1 = 7 ∧
    (rsMatrixElementSGr t 1 1 1 7 : GroupGr 3 3) = g ^ 9 * τ ^ 5 ∧
    (rsMatrixElementSGr t 1 1 2 7 : GroupGr 3 3) = g ^ 9 * τ ^ 6 ∧
    (rsMatrixElementSGr t 1 2 1 7 : GroupGr 3 3) = g ^ 18 * τ ^ 4 ∧
    (rsMatrixElementSGr t 1 2 2 7 : GroupGr 3 3) = g ^ 18 * τ ^ 5 ∧
    (rsMatrixElementSGr t 1 2 1 7 : GroupGr 3 3) ≠ g ^ 18 * τ ^ 6 := by
  intro hodd t g τ
  have hl : (legOffsetToIdempotentEquiv 3 2 hodd ⟨0, by decide⟩).1 = 7 := by
    rw [legOffsetToIdempotentEquiv_apply]
    change (legOffsetToIdempotentIndex 3 2 ⟨1, rfl⟩ ⟨0, by decide⟩).1 = 7
    simpa using congrArg List.head? example_3_7_idempotentIndices
  have hτinv : τ ^ (-(1 : ℤ)) = τ ^ 17 := by dsimp [τ]; rw [genTau_zpow, genTau_pow]; decide
  have hstar : tauStar t = τ ^ 9 := by
    rw [tauStar_def, show unitOrder 3 3 / 2 = 9 by rw [unitOrder_def]; decide]
  have hconj : τ ^ (-(1 : ℤ)) * g ^ 9 * τ ^ (1 : ℤ) = g ^ 18 := by
    dsimp [g, τ]; rw [genTau_zpow_conj_genG_pow, genG_pow]; decide
  have hr2 (j a : ℕ) (ha : τ ^ 17 * τ ^ 9 * τ ^ j * τ ^ 14 = τ ^ a) :
      (rsMatrixElementSGr t 1 2 (j + 1) 7 : GroupGr 3 3) = g ^ 18 * τ ^ a := by
    rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]
    change τ ^ (-(1 : ℤ)) * g ^ 9 * tauStar t * τ ^ j * τ ^ 14 = g ^ 18 * τ ^ a
    have hre : τ ^ (-(1 : ℤ)) * g ^ 9 * tauStar t * τ ^ j * τ ^ 14 =
        (τ ^ (-(1 : ℤ)) * g ^ 9 * τ ^ (1 : ℤ)) * (τ ^ (-(1 : ℤ)) * tauStar t * τ ^ j * τ ^ 14) := by
      group
    rw [hre, hconj, hstar, hτinv, ha]
  have h10 := hr2 0 4 (by
    rw [pow_zero, mul_one, ← pow_add, ← pow_add]; dsimp [τ]; rw [genTau_pow, genTau_pow]; decide)
  refine ⟨hl, ?_, ?_, h10, hr2 1 5 (by
    rw [pow_one, ← pow_add, ← pow_succ, ← pow_add]; dsimp [τ]; rw [genTau_pow, genTau_pow]; decide),
    ?_⟩
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]
    change τ ^ (-(0 : ℤ)) * g ^ 9 * tauStar t * τ ^ 0 * τ ^ 14 = g ^ 9 * τ ^ 5
    rw [hstar, neg_zero, zpow_zero, one_mul, pow_zero, mul_one, mul_assoc, ← pow_add]
    congr 1; dsimp [τ]; rw [genTau_pow, genTau_pow]; decide
  · rw [coe_rsMatrixElementSGr t (by decide : 1 + 1 ≤ 3), rsMatrixElementGr_def]
    change τ ^ (-(0 : ℤ)) * g ^ 9 * tauStar t * τ ^ 1 * τ ^ 14 = g ^ 9 * τ ^ 6
    rw [hstar, neg_zero, zpow_zero, one_mul, pow_one, mul_assoc, mul_assoc]
    congr 1; rw [← mul_assoc (τ ^ 9), ← pow_succ, ← pow_add]; dsimp [τ]
    rw [genTau_pow, genTau_pow]; decide
  · rw [h10]; intro h; have hr := congrArg SemidirectProduct.right (mul_left_cancel h)
    revert hr; dsimp [τ]; rw [genTau_pow, genTau_pow]; decide

/-- Counterexample to lines 548–559 of `Paper2rsl.tex` in $h'$: restricting $1 \le s \le r - 2$
at $r = 2$ leaves $W^2_0$ alone ($6 < 18 = |SG_2|$), and omitting $p^{r-s-1}$ at $p = 3, r = 3,
s = 1$ gives size $5 \ne 15 = \mathrm{sizeWs}\;3\;3\;1$. -/
theorem example_hprime_range_and_scale_erratum :
    Finset.Icc 1 (2 - 2) = ∅ ∧ (stratumW0 3 2).card < Nat.card (GroupSGr 3 2) ∧
    (2 * 1 + 1) * 3 - 2 * (1 + 1) ≠ sizeWs 3 3 1 ∧
    ∀ i : ℕ, hookDiagram ((2 * 1 + 1) * 3 - 2 * (1 + 1)) i ∉ stratumWs 3 3 1 := by
  have hp : Nat.Prime 3 := by decide
  refine ⟨by decide, ?_, by rw [sizeWs_def]; decide, fun i h ↦ ?_⟩
  · rw [card_stratumW0, card_groupSGr hp (by decide : 1 ≤ 2), unitOrder_def]; decide
  · rcases mem_stratumWs_iff.mp h with ⟨j, _, heq⟩
    have hc := congrArg YoungDiagram.card heq
    rw [card_hookDiagram, card_hookDiagram, sizeWs_def] at hc; omega

/-- All-level standard $p$-Young tableau of shape $\mu$ across all $r \ge 1$ (corresponding to
the unindexed union $\Lambda_1 = \bigcup_{r \ge 1} \Lambda_1(r)$). -/
abbrev SYTpAnyLevelGr (p : ℕ) (μ : YoungDiagram) : Type :=
  Σ r : {r : ℕ // 1 ≤ r}, SYTpGr p r.1 μ

/-- All-level standard $p$-Young tableau of shape $\mu$ for $SG_r$ across all $r \ge 1$. -/
abbrev SYTpAnyLevelSGr (p : ℕ) (μ : YoungDiagram) : Type :=
  Σ r : {r : ℕ // 1 ≤ r}, SYTpSGr p r.1 μ

/-- All-level union of same-shape $\mathrm{SYT}_p$ pairs across $\Lambda_1$. -/
abbrev SYTpAllLevelsPairGr (p : ℕ) : Type :=
  Σ μ : YoungDiagram, SYTpAnyLevelGr p μ × SYTpAnyLevelGr p μ

/-- All-level union of same-shape $\mathrm{SYT}_p$ pairs across $\Lambda_2$. -/
abbrev SYTpAllLevelsPairSGr (p : ℕ) : Type :=
  Σ μ : YoungDiagram, SYTpAnyLevelSGr p μ × SYTpAnyLevelSGr p μ

private theorem sizeV0_succ_pos {p : ℕ} (hp : 3 ≤ p) (n : ℕ) :
    0 < sizeV0 p (n + 1) := by
  have hp0 : 0 < p := by omega
  rw [sizeV0_def, unitOrder_def]
  exact Nat.mul_pos (pow_pos hp0 _) (by omega)

private theorem sizeV0_succ_injective {p : ℕ} (hp : 3 ≤ p) :
    Function.Injective (fun n : ℕ ↦ hookDiagram (sizeV0 p (n + 1)) 0) := by
  intro n₁ n₂ h
  have hc : sizeV0 p (n₁ + 1) = sizeV0 p (n₂ + 1) := by
    simpa using congrArg YoungDiagram.card h
  simp only [sizeV0_def, unitOrder_def, add_tsub_cancel_right] at hc
  exact (Nat.pow_right_injective (by omega)) (Nat.eq_of_mul_eq_mul_right (by omega) hc)

/-- Counterexample to taking the all-$r$ union $\Lambda_1$ in Theorem 3.4: for $p \ge 3$,
`SYTpAllLevelsPairGr p` is infinite, hence admits no bijection onto the finite group
`GroupGr p r`. -/
theorem infinite_sytpAllLevelsPairGr_and_no_equiv {p : ℕ} (hp : 3 ≤ p) (r : ℕ) :
    Infinite (SYTpAllLevelsPairGr p) ∧ ¬ Nonempty (SYTpAllLevelsPairGr p ≃ GroupGr p r) := by
  have : NeZero p := ⟨by omega⟩
  have hinf : Infinite (SYTpAllLevelsPairGr p) := by
    refine Infinite.of_injective
      (fun n : ℕ ↦
        let μ := hookDiagram (sizeV0 p (n + 1)) 0
        have h0 : μ ∈ stratumV0 p (n + 1) :=
          mem_stratumV0_iff.mpr ⟨0, sizeV0_succ_pos hp n, rfl⟩
        let T : SYTpAnyLevelGr p μ := ⟨⟨n + 1, by omega⟩, sytpGrOfMemStratumV0 h0⟩
        (⟨μ, (T, T)⟩ : SYTpAllLevelsPairGr p))
      (fun n₁ n₂ h ↦ sizeV0_succ_injective hp (congrArg Sigma.fst h))
  exact ⟨hinf, fun ⟨e⟩ ↦ @not_finite _ hinf (Finite.of_equiv (GroupGr p r) e.symm)⟩

/-- Counterexample to taking the all-$r$ union $\Lambda_2$ in Theorem 3.6: for $p \ge 3$,
`SYTpAllLevelsPairSGr p` is infinite, hence admits no bijection onto the finite group
`GroupSGr p r`. -/
theorem infinite_sytpAllLevelsPairSGr_and_no_equiv {p : ℕ} (hp : 3 ≤ p) (r : ℕ) :
    Infinite (SYTpAllLevelsPairSGr p) ∧ ¬ Nonempty (SYTpAllLevelsPairSGr p ≃ GroupSGr p r) := by
  have : NeZero p := ⟨by omega⟩
  have hinf : Infinite (SYTpAllLevelsPairSGr p) := by
    refine Infinite.of_injective
      (fun n : ℕ ↦
        let μ := hookDiagram (sizeV0 p (n + 1)) 0
        have h0 : μ ∈ stratumW0 p (n + 1) := by
          rw [stratumW0_eq_stratumV0]
          exact mem_stratumV0_iff.mpr ⟨0, sizeV0_succ_pos hp n, rfl⟩
        let T : SYTpAnyLevelSGr p μ := ⟨⟨n + 1, by omega⟩, sytpSGrOfMemStratumW0 h0⟩
        (⟨μ, (T, T)⟩ : SYTpAllLevelsPairSGr p))
      (fun n₁ n₂ h ↦ sizeV0_succ_injective hp (congrArg Sigma.fst h))
  exact ⟨hinf, fun ⟨e⟩ ↦ @not_finite _ hinf (Finite.of_equiv (GroupSGr p r) e.symm)⟩

/-! ### Part 5: Subsection 3.2 — Transpose Property and $p$-Knuth / $p$-Dual Knuth Equivalence -/

/-- Involution swapping the two tableaux $(P, Q) \mapsto (Q, P)$ in `SYTpPairGr p r`. -/
def swapSYTpPairGr (p r : ℕ) : SYTpPairGr p r ≃ SYTpPairGr p r where
  toFun x := ⟨x.1, (x.2.2, x.2.1)⟩
  invFun x := ⟨x.1, (x.2.2, x.2.1)⟩
  left_inv x := by rcases x with ⟨μ, ⟨P, Q⟩⟩; rfl
  right_inv x := by rcases x with ⟨μ, ⟨P, Q⟩⟩; rfl

/-- Involution swapping the two tableaux $(P, Q) \mapsto (Q, P)$ in `SYTpPairSGr p r`. -/
def swapSYTpPairSGr (p r : ℕ) : SYTpPairSGr p r ≃ SYTpPairSGr p r where
  toFun x := ⟨x.1, (x.2.2, x.2.1)⟩
  invFun x := ⟨x.1, (x.2.2, x.2.1)⟩
  left_inv x := by rcases x with ⟨μ, ⟨P, Q⟩⟩; rfl
  right_inv x := by rcases x with ⟨μ, ⟨P, Q⟩⟩; rfl

/-- **Theorem 3.8** for $G_r$ (`Paper2rsl.tex`, lines 617–622): if $(P_i, P_j)$
of shape $\mu \in V^r_s$ ($1 \le s \le r$) has Remark-1 index $l$ and corresponds under $h$ to
$\tau^{-(i - 1)} g^{p^{r - s}} \tau^* \tau^{j - 1} \tau^{l p^{s - 1}(p - 1)}$, then $(P_j, P_i)$
corresponds to $\tau^{-(j - 1)} g^{p^{r - s}} \tau^* \tau^{i - 1} \tau^{l p^{s - 1}(p - 1)}$. -/
theorem rsMapGr_swap_of_mem_stratumVs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (t : (ZMod (p ^ r))ˣ) (hs : 1 ≤ s) (hsr : s ≤ r) {μ : YoungDiagram}
    (hμ : μ ∈ stratumVs p r s) (P Q : SYTpGr p r μ) :
    let i := tableauNumberGr hodd hp r P
    let j := tableauNumberGr hodd hp r Q
    let l := (legOffsetToIdempotentEquiv p (r - s) hodd
      ⟨(μ.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp hs hμ⟩).1
    rsMapGr hodd hp t ⟨μ, (P, Q)⟩ = rsMatrixElementGr t s i j l ∧
    rsMapGr hodd hp t (swapSYTpPairGr p r ⟨μ, (P, Q)⟩) = rsMatrixElementGr t s j i l :=
  ⟨rsMapGr_of_mem_stratumVs hodd hp t hs hsr hμ P Q,
   rsMapGr_of_mem_stratumVs hodd hp t hs hsr hμ Q P⟩

/-- **Theorem 3.8** for $SG_r$ (`Paper2rsl.tex`, lines 617–622). -/
theorem rsMapSGr_swap_of_mem_stratumWs {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (t : (ZMod (p ^ r))ˣ) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) {μ : YoungDiagram}
    (hμ : μ ∈ stratumWs p r s) (P Q : SYTpSGr p r μ) :
    let i := tableauNumberSGr hodd hp r P
    let j := tableauNumberSGr hodd hp r Q
    let l := (legOffsetToIdempotentEquiv p (r - s) hodd
      ⟨(μ.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp hs hsr hμ⟩).1
    rsMapSGr hodd hp t ⟨μ, (P, Q)⟩ = rsMatrixElementSGr t s i j l ∧
    rsMapSGr hodd hp t (swapSYTpPairSGr p r ⟨μ, (P, Q)⟩) = rsMatrixElementSGr t s j i l :=
  ⟨rsMapSGr_of_mem_stratumWs hodd hp t hs hsr hμ P Q,
   rsMapSGr_of_mem_stratumWs hodd hp t hs hsr hμ Q P⟩

/-- **Definition 3.9** (`Paper2rsl.tex`, lines 623–627): single $p$-Knuth relation
$a_1 \overset{\mathfrak{p}}{\cong} a_2$ in $G_r$. -/
def PKnuthStepGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) (a₁ a₂ : GroupGr p r) : Prop :=
  ∃ s i j k l : ℕ, 1 ≤ s ∧ s ≤ r ∧
    1 ≤ i ∧ i ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ j ∧ j ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ k ∧ k ≤ p ^ (s - 1) * (p - 1) ∧
    l < p ^ (r - s) ∧
    a₁ = rsMatrixElementGr t s i j l ∧ a₂ = rsMatrixElementGr t s i k l

/-- Equivalence closure of `PKnuthStepGr` ($p$-Knuth equivalence in $G_r$). -/
def PKnuthEquivGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) : GroupGr p r → GroupGr p r → Prop :=
  Relation.EqvGen (PKnuthStepGr p r t)

/-- **Definition 3.9** (`Paper2rsl.tex`, lines 623–627): single $p$-Knuth relation in $SG_r$. -/
def PKnuthStepSGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) (a₁ a₂ : GroupSGr p r) : Prop :=
  ∃ s i j k l : ℕ, 1 ≤ s ∧ s + 1 ≤ r ∧
    1 ≤ i ∧ i ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ j ∧ j ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ k ∧ k ≤ p ^ (s - 1) * (p - 1) ∧
    l < p ^ (r - s) ∧
    a₁ = rsMatrixElementSGr t s i j l ∧ a₂ = rsMatrixElementSGr t s i k l

/-- Equivalence closure of `PKnuthStepSGr` ($p$-Knuth equivalence in $SG_r$). -/
def PKnuthEquivSGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) : GroupSGr p r → GroupSGr p r → Prop :=
  Relation.EqvGen (PKnuthStepSGr p r t)

/-- **Definition 3.10** (`Paper2rsl.tex`, lines 628–633): single $p$-dual Knuth relation
$b_1 \overset{\mathfrak{p}^*}{\cong} b_2$ in $G_r$. -/
def PDualKnuthStepGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) (b₁ b₂ : GroupGr p r) : Prop :=
  ∃ s i j k l : ℕ, 1 ≤ s ∧ s ≤ r ∧
    1 ≤ i ∧ i ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ j ∧ j ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ k ∧ k ≤ p ^ (s - 1) * (p - 1) ∧
    l < p ^ (r - s) ∧
    b₁ = rsMatrixElementGr t s i j l ∧ b₂ = rsMatrixElementGr t s k j l

/-- Equivalence closure of `PDualKnuthStepGr` ($p$-dual Knuth equivalence in $G_r$). -/
def PDualKnuthEquivGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) : GroupGr p r → GroupGr p r → Prop :=
  Relation.EqvGen (PDualKnuthStepGr p r t)

/-- **Definition 3.10** (`Paper2rsl.tex`, lines 628–633): single $p$-dual Knuth relation in
$SG_r$. -/
def PDualKnuthStepSGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) (b₁ b₂ : GroupSGr p r) : Prop :=
  ∃ s i j k l : ℕ, 1 ≤ s ∧ s + 1 ≤ r ∧
    1 ≤ i ∧ i ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ j ∧ j ≤ p ^ (s - 1) * (p - 1) ∧
    1 ≤ k ∧ k ≤ p ^ (s - 1) * (p - 1) ∧
    l < p ^ (r - s) ∧
    b₁ = rsMatrixElementSGr t s i j l ∧ b₂ = rsMatrixElementSGr t s k j l

/-- Equivalence closure of `PDualKnuthStepSGr` ($p$-dual Knuth equivalence in $SG_r$). -/
def PDualKnuthEquivSGr (p r : ℕ) (t : (ZMod (p ^ r))ˣ) : GroupSGr p r → GroupSGr p r → Prop :=
  Relation.EqvGen (PDualKnuthStepSGr p r t)

/-- First ($P_i$) shape-and-tableau component assigned to $a \in G_r$ under $h^{-1}$. -/
noncomputable def rsFirstTableauGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (a : GroupGr p r) :
    Σ μ : YoungDiagram, SYTpGr p r μ :=
  let x := (rsEquivGr hp hodd hr ht).symm a
  ⟨x.1, x.2.1⟩

/-- Second ($P_j$) shape-and-tableau component assigned to $b \in G_r$ under $h^{-1}$. -/
noncomputable def rsSecondTableauGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (b : GroupGr p r) :
    Σ μ : YoungDiagram, SYTpGr p r μ :=
  let x := (rsEquivGr hp hodd hr ht).symm b
  ⟨x.1, x.2.2⟩

/-- First ($P_i$) shape-and-tableau component assigned to $a \in SG_r$ under $(h')^{-1}$. -/
noncomputable def rsFirstTableauSGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (a : GroupSGr p r) :
    Σ μ : YoungDiagram, SYTpSGr p r μ :=
  let x := (rsEquivSGr hp hodd hr ht).symm a
  ⟨x.1, x.2.1⟩

/-- Second ($P_j$) shape-and-tableau component assigned to $b \in SG_r$ under $(h')^{-1}$. -/
noncomputable def rsSecondTableauSGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (b : GroupSGr p r) :
    Σ μ : YoungDiagram, SYTpSGr p r μ :=
  let x := (rsEquivSGr hp hodd hr ht).symm b
  ⟨x.1, x.2.2⟩

private theorem rsFirstTableauGr_eq_of_symm {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {a : GroupGr p r}
    {μ : YoungDiagram} {P Q : SYTpGr p r μ} (h : (rsEquivGr hp hodd hr ht).symm a = ⟨μ, (P, Q)⟩) :
    rsFirstTableauGr hp hodd hr ht a = ⟨μ, P⟩ := by unfold rsFirstTableauGr; rw [h]

private theorem rsSecondTableauGr_eq_of_symm {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {b : GroupGr p r}
    {μ : YoungDiagram} {P Q : SYTpGr p r μ} (h : (rsEquivGr hp hodd hr ht).symm b = ⟨μ, (P, Q)⟩) :
    rsSecondTableauGr hp hodd hr ht b = ⟨μ, Q⟩ := by unfold rsSecondTableauGr; rw [h]

private theorem rsFirstTableauSGr_eq_of_symm {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {a : GroupSGr p r}
    {μ : YoungDiagram} {P Q : SYTpSGr p r μ}
    (h : (rsEquivSGr hp hodd hr ht).symm a = ⟨μ, (P, Q)⟩) :
    rsFirstTableauSGr hp hodd hr ht a = ⟨μ, P⟩ := by unfold rsFirstTableauSGr; rw [h]

private theorem rsSecondTableauSGr_eq_of_symm {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {b : GroupSGr p r}
    {μ : YoungDiagram} {P Q : SYTpSGr p r μ}
    (h : (rsEquivSGr hp hodd hr ht).symm b = ⟨μ, (P, Q)⟩) :
    rsSecondTableauSGr hp hodd hr ht b = ⟨μ, Q⟩ := by unfold rsSecondTableauSGr; rw [h]

/-- **Theorem 3.11** (and converse characterization, `Paper2rsl.tex`, lines 634–639) for $G_r$:
$a_1, a_2 \in G_r$ are $p$-Knuth equivalent if and only if they have the exact same shape $\mu$
and first ($P_i$) tableau under $h^{-1}$. -/
theorem pKnuthEquivGr_iff_firstTableau_eq {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (a₁ a₂ : GroupGr p r) :
    PKnuthEquivGr p r t a₁ a₂ ↔
      rsFirstTableauGr hp hodd hr ht a₁ = rsFirstTableauGr hp hodd hr ht a₂ := by
  have hp3 : 3 ≤ p := hp.two_le.lt_or_eq.resolve_right
    (by rintro rfl; rcases hodd with ⟨q, hq⟩; omega)
  constructor
  · intro heqv
    induction heqv with
    | rel x y hstep =>
        rcases hstep with ⟨s, i, j, k, l, hs, hsr, hi1, hi2, hj1, hj2, hk1, hk2, hl, rfl, rfl⟩
        obtain ⟨P₁, Q₁, hP₁, _, hmap₁⟩ :=
          exists_pair_rsMapGr_eq hodd hp3 t hs hsr hi1 hi2 hj1 hj2 hl
        obtain ⟨P₂, Q₂, hP₂, _, hmap₂⟩ :=
          exists_pair_rsMapGr_eq hodd hp3 t hs hsr hi1 hi2 hk1 hk2 hl
        have hP_eq : P₁ = P₂ := tableauNumberGr_injective hodd hp3 r (hP₁.trans hP₂.symm)
        have hsym₁ := (rsEquivGr hp hodd hr ht).symm_apply_eq.mpr hmap₁.symm
        have hsym₂ := (rsEquivGr hp hodd hr ht).symm_apply_eq.mpr hmap₂.symm
        rw [rsFirstTableauGr_eq_of_symm hp hodd hr ht hsym₁,
          rsFirstTableauGr_eq_of_symm hp hodd hr ht hsym₂, hP_eq]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hfirst
    rcases hp₁ : (rsEquivGr hp hodd hr ht).symm a₁ with ⟨μ₁, ⟨P₁, Q₁⟩⟩
    rcases hp₂ : (rsEquivGr hp hodd hr ht).symm a₂ with ⟨μ₂, ⟨P₂, Q₂⟩⟩
    rw [rsFirstTableauGr_eq_of_symm hp hodd hr ht hp₁,
      rsFirstTableauGr_eq_of_symm hp hodd hr ht hp₂] at hfirst
    rcases Sigma.mk.inj_iff.mp hfirst with ⟨rfl, hP_heq⟩
    cases eq_of_heq hP_heq
    have ha₁ : a₁ = rsEquivGr hp hodd hr ht ⟨μ₁, (P₁, Q₁)⟩ :=
      (rsEquivGr hp hodd hr ht).symm_apply_eq.mp hp₁
    have ha₂ : a₂ = rsEquivGr hp hodd hr ht ⟨μ₁, (P₁, Q₂)⟩ :=
      (rsEquivGr hp hodd hr ht).symm_apply_eq.mp hp₂
    rcases mem_sytpShapesGr_iff.mp P₁.mem_sytpShapesGr with h0 | ⟨s, hs_mem, hvs⟩
    · have hQ : Q₁ = Q₂ :=
        (eq_sytpGrOfMemStratumV0 hodd hp3 h0 Q₁).trans
          (eq_sytpGrOfMemStratumV0 hodd hp3 h0 Q₂).symm
      rw [ha₁, ha₂, hQ]; exact Relation.EqvGen.refl _
    · rw [Finset.mem_Icc] at hs_mem
      have hdim := irrepDimGr_of_mem_stratumVs hodd hp3 hs_mem.1 hs_mem.2 hvs
      have hbP := tableauNumberGr_bounds hodd hp3 r P₁
      have hbQ₁ := tableauNumberGr_bounds hodd hp3 r Q₁
      have hbQ₂ := tableauNumberGr_bounds hodd hp3 r Q₂
      rw [hdim] at hbP hbQ₁ hbQ₂
      let l := (legOffsetToIdempotentEquiv p (r - s) hodd
        ⟨(μ₁.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp3 hs_mem.1 hvs⟩).1
      have hl_lt : l < p ^ (r - s) := (legOffsetToIdempotentEquiv p (r - s) hodd _).2
      refine Relation.EqvGen.rel a₁ a₂ ⟨s, tableauNumberGr hodd hp3 r P₁,
        tableauNumberGr hodd hp3 r Q₁, tableauNumberGr hodd hp3 r Q₂, l, hs_mem.1, hs_mem.2,
        hbP.1, hbP.2, hbQ₁.1, hbQ₁.2, hbQ₂.1, hbQ₂.2, hl_lt, ?_, ?_⟩
      · rw [ha₁, rsEquivGr_apply, rsMapGr_of_mem_stratumVs hodd hp3 t hs_mem.1 hs_mem.2 hvs]
      · rw [ha₂, rsEquivGr_apply, rsMapGr_of_mem_stratumVs hodd hp3 t hs_mem.1 hs_mem.2 hvs]

/-- **Theorem 3.11** (and converse characterization) for $SG_r$. -/
theorem pKnuthEquivSGr_iff_firstTableau_eq {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (a₁ a₂ : GroupSGr p r) :
    PKnuthEquivSGr p r t a₁ a₂ ↔
      rsFirstTableauSGr hp hodd hr ht a₁ = rsFirstTableauSGr hp hodd hr ht a₂ := by
  have hp3 : 3 ≤ p := hp.two_le.lt_or_eq.resolve_right
    (by rintro rfl; rcases hodd with ⟨q, hq⟩; omega)
  constructor
  · intro heqv
    induction heqv with
    | rel x y hstep =>
        rcases hstep with ⟨s, i, j, k, l, hs, hsr, hi1, hi2, hj1, hj2, hk1, hk2, hl, rfl, rfl⟩
        obtain ⟨P₁, Q₁, hP₁, _, hmap₁⟩ :=
          exists_pair_rsMapSGr_eq hodd hp3 t hs hsr hi1 hi2 hj1 hj2 hl
        obtain ⟨P₂, Q₂, hP₂, _, hmap₂⟩ :=
          exists_pair_rsMapSGr_eq hodd hp3 t hs hsr hi1 hi2 hk1 hk2 hl
        have hP_eq : P₁ = P₂ := tableauNumberSGr_injective hodd hp3 r (hP₁.trans hP₂.symm)
        have hsym₁ := (rsEquivSGr hp hodd hr ht).symm_apply_eq.mpr hmap₁.symm
        have hsym₂ := (rsEquivSGr hp hodd hr ht).symm_apply_eq.mpr hmap₂.symm
        rw [rsFirstTableauSGr_eq_of_symm hp hodd hr ht hsym₁,
          rsFirstTableauSGr_eq_of_symm hp hodd hr ht hsym₂, hP_eq]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hfirst
    rcases hp₁ : (rsEquivSGr hp hodd hr ht).symm a₁ with ⟨μ₁, ⟨P₁, Q₁⟩⟩
    rcases hp₂ : (rsEquivSGr hp hodd hr ht).symm a₂ with ⟨μ₂, ⟨P₂, Q₂⟩⟩
    rw [rsFirstTableauSGr_eq_of_symm hp hodd hr ht hp₁,
      rsFirstTableauSGr_eq_of_symm hp hodd hr ht hp₂] at hfirst
    rcases Sigma.mk.inj_iff.mp hfirst with ⟨rfl, hP_heq⟩
    cases eq_of_heq hP_heq
    have ha₁ : a₁ = rsEquivSGr hp hodd hr ht ⟨μ₁, (P₁, Q₁)⟩ :=
      (rsEquivSGr hp hodd hr ht).symm_apply_eq.mp hp₁
    have ha₂ : a₂ = rsEquivSGr hp hodd hr ht ⟨μ₁, (P₁, Q₂)⟩ :=
      (rsEquivSGr hp hodd hr ht).symm_apply_eq.mp hp₂
    rcases mem_sytpShapesSGr_iff.mp P₁.mem_sytpShapesSGr with h0 | ⟨s, hs_mem, hws⟩
    · have hQ : Q₁ = Q₂ :=
        (eq_sytpSGrOfMemStratumW0 hodd hp3 h0 Q₁).trans
          (eq_sytpSGrOfMemStratumW0 hodd hp3 h0 Q₂).symm
      rw [ha₁, ha₂, hQ]; exact Relation.EqvGen.refl _
    · rw [Finset.mem_Icc] at hs_mem
      have hsr : s + 1 ≤ r := by omega
      have hdim := irrepDimSGr_of_mem_stratumWs hodd hp3 hs_mem.1 hsr hws
      have hbP := tableauNumberSGr_bounds hodd hp3 r P₁
      have hbQ₁ := tableauNumberSGr_bounds hodd hp3 r Q₁
      have hbQ₂ := tableauNumberSGr_bounds hodd hp3 r Q₂
      rw [hdim] at hbP hbQ₁ hbQ₂
      let l := (legOffsetToIdempotentEquiv p (r - s) hodd
        ⟨(μ₁.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp3 hs_mem.1 hsr hws⟩).1
      have hl_lt : l < p ^ (r - s) := (legOffsetToIdempotentEquiv p (r - s) hodd _).2
      refine Relation.EqvGen.rel a₁ a₂ ⟨s, tableauNumberSGr hodd hp3 r P₁,
        tableauNumberSGr hodd hp3 r Q₁, tableauNumberSGr hodd hp3 r Q₂, l, hs_mem.1, hsr,
        hbP.1, hbP.2, hbQ₁.1, hbQ₁.2, hbQ₂.1, hbQ₂.2, hl_lt, ?_, ?_⟩
      · rw [ha₁, rsEquivSGr_apply, rsMapSGr_of_mem_stratumWs hodd hp3 t hs_mem.1 hsr hws]
      · rw [ha₂, rsEquivSGr_apply, rsMapSGr_of_mem_stratumWs hodd hp3 t hs_mem.1 hsr hws]

/-- **Theorem 3.12** (and converse characterization, `Paper2rsl.tex`, lines 640–645) for $G_r$:
$b_1, b_2 \in G_r$ are $p$-dual Knuth equivalent if and only if they have the exact same shape
$\mu$ and second ($P_j$) tableau under $h^{-1}$. -/
theorem pDualKnuthEquivGr_iff_secondTableau_eq {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) (b₁ b₂ : GroupGr p r) :
    PDualKnuthEquivGr p r t b₁ b₂ ↔
      rsSecondTableauGr hp hodd hr ht b₁ = rsSecondTableauGr hp hodd hr ht b₂ := by
  have hp3 : 3 ≤ p := hp.two_le.lt_or_eq.resolve_right
    (by rintro rfl; rcases hodd with ⟨q, hq⟩; omega)
  constructor
  · intro heqv
    induction heqv with
    | rel x y hstep =>
        rcases hstep with ⟨s, i, j, k, l, hs, hsr, hi1, hi2, hj1, hj2, hk1, hk2, hl, rfl, rfl⟩
        obtain ⟨P₁, Q₁, _, hQ₁, hmap₁⟩ :=
          exists_pair_rsMapGr_eq hodd hp3 t hs hsr hi1 hi2 hj1 hj2 hl
        obtain ⟨P₂, Q₂, _, hQ₂, hmap₂⟩ :=
          exists_pair_rsMapGr_eq hodd hp3 t hs hsr hk1 hk2 hj1 hj2 hl
        have hQ_eq : Q₁ = Q₂ := tableauNumberGr_injective hodd hp3 r (hQ₁.trans hQ₂.symm)
        have hsym₁ := (rsEquivGr hp hodd hr ht).symm_apply_eq.mpr hmap₁.symm
        have hsym₂ := (rsEquivGr hp hodd hr ht).symm_apply_eq.mpr hmap₂.symm
        rw [rsSecondTableauGr_eq_of_symm hp hodd hr ht hsym₁,
          rsSecondTableauGr_eq_of_symm hp hodd hr ht hsym₂, hQ_eq]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hsecond
    rcases hp₁ : (rsEquivGr hp hodd hr ht).symm b₁ with ⟨μ₁, ⟨P₁, Q₁⟩⟩
    rcases hp₂ : (rsEquivGr hp hodd hr ht).symm b₂ with ⟨μ₂, ⟨P₂, Q₂⟩⟩
    rw [rsSecondTableauGr_eq_of_symm hp hodd hr ht hp₁,
      rsSecondTableauGr_eq_of_symm hp hodd hr ht hp₂] at hsecond
    rcases Sigma.mk.inj_iff.mp hsecond with ⟨rfl, hQ_heq⟩
    cases eq_of_heq hQ_heq
    have hb₁ : b₁ = rsEquivGr hp hodd hr ht ⟨μ₁, (P₁, Q₁)⟩ :=
      (rsEquivGr hp hodd hr ht).symm_apply_eq.mp hp₁
    have hb₂ : b₂ = rsEquivGr hp hodd hr ht ⟨μ₁, (P₂, Q₁)⟩ :=
      (rsEquivGr hp hodd hr ht).symm_apply_eq.mp hp₂
    rcases mem_sytpShapesGr_iff.mp Q₁.mem_sytpShapesGr with h0 | ⟨s, hs_mem, hvs⟩
    · have hP : P₁ = P₂ :=
        (eq_sytpGrOfMemStratumV0 hodd hp3 h0 P₁).trans
          (eq_sytpGrOfMemStratumV0 hodd hp3 h0 P₂).symm
      rw [hb₁, hb₂, hP]; exact Relation.EqvGen.refl _
    · rw [Finset.mem_Icc] at hs_mem
      have hdim := irrepDimGr_of_mem_stratumVs hodd hp3 hs_mem.1 hs_mem.2 hvs
      have hbP₁ := tableauNumberGr_bounds hodd hp3 r P₁
      have hbP₂ := tableauNumberGr_bounds hodd hp3 r P₂
      have hbQ := tableauNumberGr_bounds hodd hp3 r Q₁
      rw [hdim] at hbP₁ hbP₂ hbQ
      let l := (legOffsetToIdempotentEquiv p (r - s) hodd
        ⟨(μ₁.colLen 0 - 1) - legMinVs p r s, legOffset_vs_lt hp3 hs_mem.1 hvs⟩).1
      have hl_lt : l < p ^ (r - s) := (legOffsetToIdempotentEquiv p (r - s) hodd _).2
      refine Relation.EqvGen.rel b₁ b₂ ⟨s, tableauNumberGr hodd hp3 r P₁,
        tableauNumberGr hodd hp3 r Q₁, tableauNumberGr hodd hp3 r P₂, l, hs_mem.1, hs_mem.2,
        hbP₁.1, hbP₁.2, hbQ.1, hbQ.2, hbP₂.1, hbP₂.2, hl_lt, ?_, ?_⟩
      · rw [hb₁, rsEquivGr_apply, rsMapGr_of_mem_stratumVs hodd hp3 t hs_mem.1 hs_mem.2 hvs]
      · rw [hb₂, rsEquivGr_apply, rsMapGr_of_mem_stratumVs hodd hp3 t hs_mem.1 hs_mem.2 hvs]

/-- **Theorem 3.12** (and converse characterization) for $SG_r$. -/
theorem pDualKnuthEquivSGr_iff_secondTableau_eq {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r)
    (b₁ b₂ : GroupSGr p r) :
    PDualKnuthEquivSGr p r t b₁ b₂ ↔
      rsSecondTableauSGr hp hodd hr ht b₁ = rsSecondTableauSGr hp hodd hr ht b₂ := by
  have hp3 : 3 ≤ p := hp.two_le.lt_or_eq.resolve_right
    (by rintro rfl; rcases hodd with ⟨q, hq⟩; omega)
  constructor
  · intro heqv
    induction heqv with
    | rel x y hstep =>
        rcases hstep with ⟨s, i, j, k, l, hs, hsr, hi1, hi2, hj1, hj2, hk1, hk2, hl, rfl, rfl⟩
        obtain ⟨P₁, Q₁, _, hQ₁, hmap₁⟩ :=
          exists_pair_rsMapSGr_eq hodd hp3 t hs hsr hi1 hi2 hj1 hj2 hl
        obtain ⟨P₂, Q₂, _, hQ₂, hmap₂⟩ :=
          exists_pair_rsMapSGr_eq hodd hp3 t hs hsr hk1 hk2 hj1 hj2 hl
        have hQ_eq : Q₁ = Q₂ := tableauNumberSGr_injective hodd hp3 r (hQ₁.trans hQ₂.symm)
        have hsym₁ := (rsEquivSGr hp hodd hr ht).symm_apply_eq.mpr hmap₁.symm
        have hsym₂ := (rsEquivSGr hp hodd hr ht).symm_apply_eq.mpr hmap₂.symm
        rw [rsSecondTableauSGr_eq_of_symm hp hodd hr ht hsym₁,
          rsSecondTableauSGr_eq_of_symm hp hodd hr ht hsym₂, hQ_eq]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hsecond
    rcases hp₁ : (rsEquivSGr hp hodd hr ht).symm b₁ with ⟨μ₁, ⟨P₁, Q₁⟩⟩
    rcases hp₂ : (rsEquivSGr hp hodd hr ht).symm b₂ with ⟨μ₂, ⟨P₂, Q₂⟩⟩
    rw [rsSecondTableauSGr_eq_of_symm hp hodd hr ht hp₁,
      rsSecondTableauSGr_eq_of_symm hp hodd hr ht hp₂] at hsecond
    rcases Sigma.mk.inj_iff.mp hsecond with ⟨rfl, hQ_heq⟩
    cases eq_of_heq hQ_heq
    have hb₁ : b₁ = rsEquivSGr hp hodd hr ht ⟨μ₁, (P₁, Q₁)⟩ :=
      (rsEquivSGr hp hodd hr ht).symm_apply_eq.mp hp₁
    have hb₂ : b₂ = rsEquivSGr hp hodd hr ht ⟨μ₁, (P₂, Q₁)⟩ :=
      (rsEquivSGr hp hodd hr ht).symm_apply_eq.mp hp₂
    rcases mem_sytpShapesSGr_iff.mp Q₁.mem_sytpShapesSGr with h0 | ⟨s, hs_mem, hws⟩
    · have hP : P₁ = P₂ :=
        (eq_sytpSGrOfMemStratumW0 hodd hp3 h0 P₁).trans
          (eq_sytpSGrOfMemStratumW0 hodd hp3 h0 P₂).symm
      rw [hb₁, hb₂, hP]; exact Relation.EqvGen.refl _
    · rw [Finset.mem_Icc] at hs_mem
      have hsr : s + 1 ≤ r := by omega
      have hdim := irrepDimSGr_of_mem_stratumWs hodd hp3 hs_mem.1 hsr hws
      have hbP₁ := tableauNumberSGr_bounds hodd hp3 r P₁
      have hbP₂ := tableauNumberSGr_bounds hodd hp3 r P₂
      have hbQ := tableauNumberSGr_bounds hodd hp3 r Q₁
      rw [hdim] at hbP₁ hbP₂ hbQ
      let l := (legOffsetToIdempotentEquiv p (r - s) hodd
        ⟨(μ₁.colLen 0 - 1) - legMinWs p r s, legOffset_ws_lt hp3 hs_mem.1 hsr hws⟩).1
      have hl_lt : l < p ^ (r - s) := (legOffsetToIdempotentEquiv p (r - s) hodd _).2
      refine Relation.EqvGen.rel b₁ b₂ ⟨s, tableauNumberSGr hodd hp3 r P₁,
        tableauNumberSGr hodd hp3 r Q₁, tableauNumberSGr hodd hp3 r P₂, l, hs_mem.1, hsr,
        hbP₁.1, hbP₁.2, hbQ.1, hbQ.2, hbP₂.1, hbP₂.2, hl_lt, ?_, ?_⟩
      · rw [hb₁, rsEquivSGr_apply, rsMapSGr_of_mem_stratumWs hodd hp3 t hs_mem.1 hsr hws]
      · rw [hb₂, rsEquivSGr_apply, rsMapSGr_of_mem_stratumWs hodd hp3 t hs_mem.1 hsr hws]

end Papers.arxiv_2507_00580
