module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "About the Bohr-Sommerfeld
   polytope and the multiplicative SU(2)-eigenvalue problem for the trinion", arXiv:2506.16681
   (v1, 29-Jan-2025-Trinion-Quantum-Horn.tex), https://arxiv.org/abs/2506.16681v1. Original paper
   copyright (c) 2025 Nathan Grieve, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.FlagVariety.MultiplicativeHorn.Belkale
public import Papers.arxiv_2506_16681.MomentMapImage

/-!
# Quantum Horn Inequalities and the Bohr–Sommerfeld Polytope for the Trinion

This module formalizes the general $\mathrm{SU}(n)$ Multiplicative Horn Theorem in terms of the
special unitary Weyl alcove $\Delta(n)$ and genus-zero Grassmannian Gromov–Witten intersection
numbers, establishes the explicit rank-$2$ dictionary between the holonomy angle parametrization
$[0, \pi]$ (`Trinion.conjRep`, `Trinion.conjClass`) and the Weyl alcove $\Delta(2)$
(`Matrix.su2AlcoveVec`, `Matrix.specialUnitaryAlcove 2`), and proves the equivalence between the
quantum Horn inequalities on $\mathrm{Gr}(1, 2) = \mathbb{P}^1$ and the four facet inequalities of
the Bohr–Sommerfeld tetrahedron $\Delta \subseteq [0, \pi]^3$, from Nathan Grieve, *About the
Bohr-Sommerfeld polytope and the multiplicative $\mathrm{SU}(2)$-eigenvalue problem for the trinion*
(`arXiv:2506.16681v1`).

For arbitrary rank $n$ and factor count $s$, `Trinion.belkale_multiplicative_horn_iff` states
background Theorem 1.2 conditionally on `AlgebraicGeometry.MultiplicativeHornProperty n s`. All
rank-$2$ alcove-bridge and three-factor trinion results in this module — including
`Trinion.quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron`, the full $n = 2$,
$s = 3$ specialization `Trinion.belkale_multiplicative_horn_su2_fin_three_iff` and
`Trinion.multiplicativeHornProperty_two_three`, the characterizations
`Trinion.mem_multiplicativeHornLocus_two_three_iff` and
`Trinion.mem_multiplicativeHornLocus_two_three_iff_quantumHornCondition`, the homeomorphisms
`Trinion.bohrSommerfeldHomeomorphMultiplicativeHornLocus` and
`Trinion.repSpaceHomeomorphMultiplicativeHornLocus`, and the interior witness
`Trinion.su2AlcoveVec_pi_div_two_mem_multiplicativeHornLocus` — are proved in Lean with standard
axioms, combining the Jeffrey–Weitsman moment-map characterization from
`Papers.arxiv_2506_16681.MomentMapImage` with the closed Gromov–Witten evaluation on
$\mathrm{Gr}(1, 2)$.

## Main declarations

* **General $\mathrm{SU}(n)$ Multiplicative Horn characterization**:
  * `Trinion.belkale_multiplicative_horn_iff`: characterization of $s$-tuples of
    $\mathrm{SU}(n)$-conjugacy classes in $\Delta(n)$ admitting matrices $A_1, \dots, A_s \in
    \mathrm{SU}(n)$ with $A_1 \cdots A_s = 1$ via the quantum Gromov–Witten inequalities
    $\sum_{j=1}^s \sum_{k \in I_j} \alpha_{j, k} \le d$ whenever
    $\langle \sigma_{I_1}, \dots, \sigma_{I_s} \rangle_d = 1$ (under
    `AlgebraicGeometry.MultiplicativeHornProperty n s`).
* **Rank-$2$ dictionary between $[0, \pi]$ and the Weyl alcove $\Delta(2)$** (proved in Lean with
  standard axioms):
  * `Trinion.conjRep_eq_specialUnitaryAlcoveDiag_su2AlcoveVec`,
    `Trinion.mem_specialUnitaryAlcoveConjClass_su2AlcoveVec_iff`: identification of $C(\theta)$ and
    $\mathrm{C}(\theta)$ with `Matrix.specialUnitaryAlcoveDiag` and
    `Matrix.specialUnitaryAlcoveConjClass` at `Matrix.su2AlcoveVec θ` (complementing
    `Matrix.su2AlcoveHomeomorphIcc`).
* **Three-factor $\mathrm{SU}(2)$ quantum Horn ↔ Bohr–Sommerfeld equivalence** (proved in Lean with
  standard axioms):
  * `Trinion.grassmannianGW_su2_fin_three_classical_zero_one_one`,
    `Trinion.grassmannianGW_su2_fin_three_classical_one_zero_one`,
    `Trinion.grassmannianGW_su2_fin_three_classical_one_one_zero`,
    `Trinion.grassmannianGW_su2_fin_three_quantum_zero_zero_zero`: explicit match between the three
    classical ($d = 0$) and single degree-$1$ quantum Gromov–Witten invariants equal to $1$ on
    $\mathrm{Gr}(1, 2)$ and the four bounding facets of $\Delta$.
  * `Trinion.quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron`: equivalence of
    `AlgebraicGeometry.quantumHornCondition` on `fun j ↦ Matrix.su2AlcoveVec (θ j)` with
    $\theta \in \Delta$.
  * `Trinion.belkale_multiplicative_horn_su2_fin_three_iff` and
    `Trinion.multiplicativeHornProperty_two_three`: the $n = 2$, $s = 3$ specialization of the
    Multiplicative Horn Theorem on arbitrary $\alpha : \mathrm{Fin}\, 3 \to \Delta(2)$, proved in
    standard Lean axioms.
  * `Trinion.mem_multiplicativeHornLocus_two_three_iff_quantumHornCondition`,
    `Trinion.mem_multiplicativeHornLocus_two_three_iff`,
    `Trinion.su2AlcoveVec_mem_multiplicativeHornLocus_two_three_iff`,
    `Trinion.bohrSommerfeldHomeomorphMultiplicativeHornLocus`,
    `Trinion.repSpaceHomeomorphMultiplicativeHornLocus`,
    `Trinion.su2AlcoveVec_pi_div_two_mem_multiplicativeHornLocus`: characterizations of
    `AlgebraicGeometry.multiplicativeHornLocus 2 3`, topological homeomorphisms
    $\Delta \simeq_{\mathrm{top}} \mathcal{H}(2, 3)$ and
    $\mathcal{M} \simeq_{\mathrm{top}} \mathcal{H}(2, 3)$, and non-degenerate interior witness at
    $\theta = (\pi/2, \pi/2, \pi/2)$.

## Source correspondence

Specification file: `29-Jan-2025-Trinion-Quantum-Horn.tex`
(`arXiv:2506.16681v1`).
* Section 1, Problem 1.1 (, lines 197–206) and
  Weyl alcove parametrization $\Delta(n)$ (lines 210–237): modeled via
  `Matrix.specialUnitaryAlcove`, `Matrix.specialUnitaryAlcoveDiag`,
  `Matrix.specialUnitaryAlcoveConjClass`, and `AlgebraicGeometry.multiplicativeHornLocus`.
* Section 1, Theorem 1.2 (, lines 241–269):
  `Trinion.belkale_multiplicative_horn_iff` (general $n, s$, under
  `AlgebraicGeometry.MultiplicativeHornProperty n s`) and
  `Trinion.belkale_multiplicative_horn_su2_fin_three_iff` ($n = 2, s = 3$, unconditional).
* Section 1, comparison between Theorem 1.2 and Theorem 1.3
  (, lines 271–333): `Matrix.su2AlcoveHomeomorphIcc`,
  `Trinion.quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron`,
  `Trinion.belkale_multiplicative_horn_su2_fin_three_iff`, and
  `Trinion.mem_multiplicativeHornLocus_two_three_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16681

open PaperLib

namespace Trinion

/-! ### 1. General $\mathrm{SU}(n)$ Multiplicative Horn Theorem -/

/-- **Belkale–Agnihotri–Woodward–Teleman Multiplicative Horn Characterization**: assuming
`AlgebraicGeometry.MultiplicativeHornProperty n s`, for any collection of
$\mathrm{SU}(n)$-conjugacy classes $\alpha_0, \dots, \alpha_{s - 1} \in \Delta(n)$, there exist
matrices $A_0, \dots, A_{s - 1} \in \mathrm{SU}(n)$ in the respective conjugacy classes satisfying
$A_0 \cdots A_{s - 1} = 1$ if and only if for all integers $r, d$ with $0 < r < n$ and $d \ge 0$
and all $s$-tuples of $r$-element subsets $I_0, \dots, I_{s - 1} \subseteq \mathrm{Fin}\, n$ with
quantum Gromov–Witten intersection number $\langle \sigma_{I_0}, \dots, \sigma_{I_{s - 1}} \rangle_d
= 1$, one has $\sum_{j=0}^{s-1} \sum_{k \in I_j} \alpha_{j, k} \le d$.

See `Trinion.belkale_multiplicative_horn_su2_fin_three_iff` and
`Trinion.multiplicativeHornProperty_two_three` below for the unconditional $n = 2$, $s = 3$ trinion
case proved under standard Lean axioms. -/
theorem belkale_multiplicative_horn_iff {n s : ℕ}
    (hHorn : AlgebraicGeometry.MultiplicativeHornProperty n s)
    {α : Fin s → Fin n → ℝ} (hα : ∀ j : Fin s, α j ∈ Matrix.specialUnitaryAlcove n) :
    (∃ A : Fin s → Matrix.specialUnitaryGroup (Fin n) ℂ,
      (∀ j : Fin s, A j ∈ Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      (∀ (r d : ℕ) (hr₀ : 0 < r) (hrn : r < n) (I : Fin s → Finset (Fin n))
        (hI : ∀ j : Fin s, (I j).card = r),
        AlgebraicGeometry.grassmannianGW r n hr₀ hrn I hI d = 1 →
          ∑ j : Fin s, ∑ k ∈ I j, α j k ≤ (d : ℝ)) :=
  (AlgebraicGeometry.multiplicativeHornProperty_iff.mp hHorn hα).trans
    AlgebraicGeometry.quantumHornCondition_iff

/-! ### 2. Rank-$2$ Dictionary Between $[0, \pi]$ and the Weyl Alcove $\Delta(2)$ -/

/-- For every angle $\theta \in \mathbb{R}$, the diagonal $\mathrm{SU}(2)$-conjugacy representative
$C(\theta)$ coincides with the Weyl alcove diagonal matrix associated to `Matrix.su2AlcoveVec θ`. -/
theorem conjRep_eq_specialUnitaryAlcoveDiag_su2AlcoveVec (θ : ℝ) :
    conjRep θ = Matrix.specialUnitaryAlcoveDiag (Matrix.su2AlcoveVec θ)
      (Matrix.sum_su2AlcoveVec θ) := by
  rw [conjRep_def, Matrix.specialUnitaryAlcoveDiag_su2AlcoveVec]

/-- A matrix $A \in \mathrm{SU}(2)$ belongs to the Weyl alcove conjugacy class of
`Matrix.su2AlcoveVec θ` if and only if it belongs to `Trinion.conjClass θ`. -/
theorem mem_specialUnitaryAlcoveConjClass_su2AlcoveVec_iff {θ : ℝ} {A : TauCeti.SU2} :
    A ∈ Matrix.specialUnitaryAlcoveConjClass (Matrix.su2AlcoveVec θ)
        (Matrix.sum_su2AlcoveVec θ) ↔
      A ∈ conjClass θ := by
  rw [Matrix.mem_specialUnitaryAlcoveConjClass_iff, mem_conjClass_iff,
    conjRep_eq_specialUnitaryAlcoveDiag_su2AlcoveVec]

/-! ### 3. Three-Factor $\mathrm{SU}(2)$ Quantum Horn ↔ Bohr–Sommerfeld Equivalence -/

private lemma div_two_mul_pi_nonpos_iff {x : ℝ} : x / (2 * Real.pi) ≤ 0 ↔ x ≤ 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_nonpos_iff]
  exact ⟨fun h ↦ by rcases h with ⟨_, hbad⟩ | ⟨hle, _⟩ <;> linarith,
    fun h ↦ Or.inr ⟨h, h2pi.le⟩⟩

private lemma sum_fin_three_singleton_su2AlcoveVec (θ : Fin 3 → ℝ) (k₀ k₁ k₂ : Fin 2) :
    (∑ j : Fin 3, ∑ k ∈ (![({k₀} : Finset (Fin 2)), {k₁}, {k₂}] : Fin 3 → Finset (Fin 2)) j,
        Matrix.su2AlcoveVec (θ j) k) =
      Matrix.su2AlcoveVec (θ 0) k₀ + Matrix.su2AlcoveVec (θ 1) k₁ +
        Matrix.su2AlcoveVec (θ 2) k₂ := by
  simp [Fin.sum_univ_three]

/-- First classical ($d = 0$) Gromov–Witten facet on $\mathrm{Gr}(1, 2) = \mathbb{P}^1$: the
invariant at $I = (\{0\}, \{1\}, \{1\})$ equals $1$, and its Horn inequality on
`fun j ↦ Matrix.su2AlcoveVec (θ j)` is equivalent to $\theta_0 - \theta_1 \le \theta_2$. -/
theorem grassmannianGW_su2_fin_three_classical_zero_one_one (θ : Fin 3 → ℝ) :
    let I : Fin 3 → Finset (Fin 2) := ![{0}, {1}, {1}]
    let hI : ∀ j : Fin 3, (I j).card = 1 := fun j ↦ by fin_cases j <;> decide
    AlgebraicGeometry.grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 0 = 1 ∧
      ((∑ j : Fin 3, ∑ k ∈ I j, Matrix.su2AlcoveVec (θ j) k ≤ (0 : ℝ)) ↔
        θ 0 - θ 1 ≤ θ 2) := by
  dsimp only
  refine ⟨(AlgebraicGeometry.grassmannianGW_one_two_fin_three_eq_one_iff _ _ 0).mpr
    (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩), ?_⟩
  rw [sum_fin_three_singleton_su2AlcoveVec, Matrix.su2AlcoveVec_apply_zero,
    Matrix.su2AlcoveVec_apply_one, Matrix.su2AlcoveVec_apply_one,
    show θ 0 / (2 * Real.pi) + -(θ 1 / (2 * Real.pi)) + -(θ 2 / (2 * Real.pi)) =
      (θ 0 - θ 1 - θ 2) / (2 * Real.pi) by ring,
    div_two_mul_pi_nonpos_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Second classical ($d = 0$) Gromov–Witten facet on $\mathrm{Gr}(1, 2) = \mathbb{P}^1$: the
invariant at $I = (\{1\}, \{0\}, \{1\})$ equals $1$, and its Horn inequality on
`fun j ↦ Matrix.su2AlcoveVec (θ j)` is equivalent to $-\theta_0 + \theta_1 \le \theta_2$. -/
theorem grassmannianGW_su2_fin_three_classical_one_zero_one (θ : Fin 3 → ℝ) :
    let I : Fin 3 → Finset (Fin 2) := ![{1}, {0}, {1}]
    let hI : ∀ j : Fin 3, (I j).card = 1 := fun j ↦ by fin_cases j <;> decide
    AlgebraicGeometry.grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 0 = 1 ∧
      ((∑ j : Fin 3, ∑ k ∈ I j, Matrix.su2AlcoveVec (θ j) k ≤ (0 : ℝ)) ↔
        -θ 0 + θ 1 ≤ θ 2) := by
  dsimp only
  refine ⟨(AlgebraicGeometry.grassmannianGW_one_two_fin_three_eq_one_iff _ _ 0).mpr
    (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩), ?_⟩
  rw [sum_fin_three_singleton_su2AlcoveVec, Matrix.su2AlcoveVec_apply_one,
    Matrix.su2AlcoveVec_apply_zero, Matrix.su2AlcoveVec_apply_one,
    show -(θ 0 / (2 * Real.pi)) + θ 1 / (2 * Real.pi) + -(θ 2 / (2 * Real.pi)) =
      (-θ 0 + θ 1 - θ 2) / (2 * Real.pi) by ring,
    div_two_mul_pi_nonpos_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Third classical ($d = 0$) Gromov–Witten facet on $\mathrm{Gr}(1, 2) = \mathbb{P}^1$: the
invariant at $I = (\{1\}, \{1\}, \{0\})$ equals $1$, and its Horn inequality on
`fun j ↦ Matrix.su2AlcoveVec (θ j)` is equivalent to $\theta_2 \le \theta_0 + \theta_1$. -/
theorem grassmannianGW_su2_fin_three_classical_one_one_zero (θ : Fin 3 → ℝ) :
    let I : Fin 3 → Finset (Fin 2) := ![{1}, {1}, {0}]
    let hI : ∀ j : Fin 3, (I j).card = 1 := fun j ↦ by fin_cases j <;> decide
    AlgebraicGeometry.grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 0 = 1 ∧
      ((∑ j : Fin 3, ∑ k ∈ I j, Matrix.su2AlcoveVec (θ j) k ≤ (0 : ℝ)) ↔
        θ 2 ≤ θ 0 + θ 1) := by
  dsimp only
  refine ⟨(AlgebraicGeometry.grassmannianGW_one_two_fin_three_eq_one_iff _ _ 0).mpr
    (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩), ?_⟩
  rw [sum_fin_three_singleton_su2AlcoveVec, Matrix.su2AlcoveVec_apply_one,
    Matrix.su2AlcoveVec_apply_one, Matrix.su2AlcoveVec_apply_zero,
    show -(θ 0 / (2 * Real.pi)) + -(θ 1 / (2 * Real.pi)) + θ 2 / (2 * Real.pi) =
      (θ 2 - (θ 0 + θ 1)) / (2 * Real.pi) by ring,
    div_two_mul_pi_nonpos_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Unique degree-$1$ quantum Gromov–Witten facet on $\mathrm{Gr}(1, 2) = \mathbb{P}^1$: the
invariant at $I = (\{0\}, \{0\}, \{0\})$ and $d = 1$ equals $1$, and its quantum Horn inequality on
`fun j ↦ Matrix.su2AlcoveVec (θ j)` is equivalent to
$\theta_2 \le 2\pi - (\theta_0 + \theta_1)$. -/
theorem grassmannianGW_su2_fin_three_quantum_zero_zero_zero (θ : Fin 3 → ℝ) :
    let I : Fin 3 → Finset (Fin 2) := fun _ ↦ {0}
    let hI : ∀ j : Fin 3, (I j).card = 1 := fun _ ↦ Finset.card_singleton 0
    AlgebraicGeometry.grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 1 = 1 ∧
      ((∑ j : Fin 3, ∑ k ∈ I j, Matrix.su2AlcoveVec (θ j) k ≤ (1 : ℝ)) ↔
        θ 2 ≤ 2 * Real.pi - (θ 0 + θ 1)) := by
  dsimp only
  let I : Fin 3 → Finset (Fin 2) := fun _ ↦ {0}
  have hI : ∀ j : Fin 3, (I j).card = 1 := fun _ ↦ Finset.card_singleton 0
  have hgw : AlgebraicGeometry.grassmannianGW 1 2 Nat.one_pos Nat.one_lt_two I hI 1 = 1 :=
    (AlgebraicGeometry.grassmannianGW_one_two_fin_three_eq_one_iff I hI 1).mpr
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  refine ⟨hgw, ?_⟩
  have hsum : (∑ j : Fin 3, ∑ k ∈ I j, Matrix.su2AlcoveVec (θ j) k) =
      (θ 0 + θ 1 + θ 2) / (2 * Real.pi) := by
    simp only [I, Fin.sum_univ_three, Finset.sum_singleton, Matrix.su2AlcoveVec_apply_zero]
    ring
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hsum, div_le_one h2pi]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Quantum Horn ↔ Bohr–Sommerfeld Equivalence**: for any real triple
$\theta : \mathrm{Fin}\, 3 \to \mathbb{R}$, the rank-$2$ alcove tuple
`fun j ↦ Matrix.su2AlcoveVec (θ j)` satisfies `AlgebraicGeometry.quantumHornCondition` if and only
if $\theta$ belongs to the Bohr–Sommerfeld tetrahedron $\Delta$. -/
theorem quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron {θ : Fin 3 → ℝ} :
    AlgebraicGeometry.quantumHornCondition (fun j : Fin 3 ↦ Matrix.su2AlcoveVec (θ j)) ↔
      θ ∈ bohrSommerfeldTetrahedron := by
  rw [AlgebraicGeometry.quantumHornCondition_iff, mem_bohrSommerfeldTetrahedron_iff]
  obtain ⟨hgw1, hiff1⟩ := grassmannianGW_su2_fin_three_classical_zero_one_one θ
  obtain ⟨hgw2, hiff2⟩ := grassmannianGW_su2_fin_three_classical_one_zero_one θ
  obtain ⟨hgw3, hiff3⟩ := grassmannianGW_su2_fin_three_classical_one_one_zero θ
  obtain ⟨hgw4, hiff4⟩ := grassmannianGW_su2_fin_three_quantum_zero_zero_zero θ
  constructor
  · intro hq
    have h1 :=
      hq 1 0 Nat.one_pos Nat.one_lt_two ![{0}, {1}, {1}] (fun j ↦ by fin_cases j <;> decide) hgw1
    have h2 :=
      hq 1 0 Nat.one_pos Nat.one_lt_two ![{1}, {0}, {1}] (fun j ↦ by fin_cases j <;> decide) hgw2
    have h3 :=
      hq 1 0 Nat.one_pos Nat.one_lt_two ![{1}, {1}, {0}] (fun j ↦ by fin_cases j <;> decide) hgw3
    have h4 :=
      hq 1 1 Nat.one_pos Nat.one_lt_two (fun _ ↦ {0}) (fun _ ↦ Finset.card_singleton 0) hgw4
    rw [Nat.cast_zero] at h1 h2 h3
    rw [Nat.cast_one] at h4
    exact ⟨hiff1.mp h1, hiff2.mp h2, hiff3.mp h3, hiff4.mp h4⟩
  · rintro ⟨hf1, hf2, hf3, hf4⟩ r d hr₀ hrn I hI hgw
    obtain rfl : r = 1 := by omega
    have hcases :=
      (AlgebraicGeometry.grassmannianGW_one_two_fin_three_eq_one_iff I hI d).mp hgw
    rcases hcases with ⟨rfl, ⟨hI0, hI1, hI2⟩ | ⟨hI0, hI1, hI2⟩ | ⟨hI0, hI1, hI2⟩⟩ |
      ⟨rfl, hI0, hI1, hI2⟩
    · have heq : I = ![{0}, {1}, {1}] := by
        ext j x; fin_cases j <;> simp [hI0, hI1, hI2]
      subst heq
      simpa only [Nat.cast_zero] using hiff1.mpr hf1
    · have heq : I = ![{1}, {0}, {1}] := by
        ext j x; fin_cases j <;> simp [hI0, hI1, hI2]
      subst heq
      simpa only [Nat.cast_zero] using hiff2.mpr hf2
    · have heq : I = ![{1}, {1}, {0}] := by
        ext j x; fin_cases j <;> simp [hI0, hI1, hI2]
      subst heq
      simpa only [Nat.cast_zero] using hiff3.mpr hf3
    · have heq : I = fun _ : Fin 3 ↦ ({0} : Finset (Fin 2)) := by
        ext j x; fin_cases j <;> simp [hI0, hI1, hI2]
      subst heq
      simpa only [Nat.cast_one] using hiff4.mpr hf4

/-- **Three-Factor $\mathrm{SU}(2)$ Multiplicative Horn Theorem** (proved in Lean with standard
axioms): for every triple $\alpha : \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2 \to \mathbb{R}$ in the
special unitary Weyl alcove $\Delta(2)$, there exist matrices
$A_0, A_1, A_2 \in \mathrm{SU}(2)$ in the conjugacy classes of $\alpha_0, \alpha_1, \alpha_2$ with
ordered product $1$ if and only if for all $0 < r < 2$, all $d \in \mathbb{N}$, and all triples of
$r$-element subsets $I_0, I_1, I_2 \subseteq \mathrm{Fin}\, 2$ with
$\langle \sigma_{I_0}, \sigma_{I_1}, \sigma_{I_2} \rangle_d = 1$, one has
$\sum_{j=0}^2 \sum_{k \in I_j} \alpha_{j, k} \le d$. -/
theorem belkale_multiplicative_horn_su2_fin_three_iff {α : Fin 3 → Fin 2 → ℝ}
    (hα : ∀ j : Fin 3, α j ∈ Matrix.specialUnitaryAlcove 2) :
    (∃ A : Fin 3 → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ j : Fin 3, A j ∈ Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
        (List.ofFn A).prod = 1) ↔
      (∀ (r d : ℕ) (hr₀ : 0 < r) (hrn : r < 2) (I : Fin 3 → Finset (Fin 2))
        (hI : ∀ j : Fin 3, (I j).card = r),
        AlgebraicGeometry.grassmannianGW r 2 hr₀ hrn I hI d = 1 →
          ∑ j : Fin 3, ∑ k ∈ I j, α j k ≤ (d : ℝ)) := by
  let θ : Fin 3 → ℝ := fun j ↦ (Matrix.su2AlcoveHomeomorphIcc.symm ⟨α j, hα j⟩ : ℝ)
  have hθ : ∀ j : Fin 3, θ j ∈ Set.Icc (0 : ℝ) Real.pi :=
    fun j ↦ (Matrix.su2AlcoveHomeomorphIcc.symm ⟨α j, hα j⟩).2
  have hvec : ∀ j : Fin 3, Matrix.su2AlcoveVec (θ j) = α j := fun j ↦ by
    have happ :=
      congrArg Subtype.val (Matrix.su2AlcoveHomeomorphIcc.apply_symm_apply ⟨α j, hα j⟩)
    rwa [Matrix.su2AlcoveHomeomorphIcc_apply] at happ
  have hfun : (fun j : Fin 3 ↦ Matrix.su2AlcoveVec (θ j)) = α := funext hvec
  have hconj (A : Fin 3 → TauCeti.SU2) (j : Fin 3) :
      A j ∈ Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2 ↔
        A j ∈ conjClass (θ j) := by
    have hdiag : Matrix.specialUnitaryAlcoveDiag (α j) (hα j).2.2 =
        Matrix.specialUnitaryAlcoveDiag (Matrix.su2AlcoveVec (θ j))
          (Matrix.sum_su2AlcoveVec (θ j)) := by
      congr 1
      exact (hvec j).symm
    rw [Matrix.mem_specialUnitaryAlcoveConjClass_iff, hdiag,
      ← Matrix.mem_specialUnitaryAlcoveConjClass_iff,
      mem_specialUnitaryAlcoveConjClass_su2AlcoveVec_iff]
  have hprod (A : Fin 3 → TauCeti.SU2) : (List.ofFn A).prod = A 0 * A 1 * A 2 := by
    simp [List.ofFn_succ, mul_assoc]
  have hlhs :
      (∃ A : Fin 3 → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ j : Fin 3, A j ∈ Matrix.specialUnitaryAlcoveConjClass (α j) (hα j).2.2) ∧
          (List.ofFn A).prod = 1) ↔
      (∃ A : Fin 3 → TauCeti.SU2,
        (∀ j : Fin 3, A j ∈ conjClass (θ j)) ∧ A 0 * A 1 * A 2 = 1) :=
    exists_congr fun A ↦ and_congr (forall_congr' (hconj A)) (by rw [hprod A])
  rw [hlhs, su2_trinion_eigenvalue_iff hθ,
    ← quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron, hfun,
    AlgebraicGeometry.quantumHornCondition_iff]

/-- **Unconditional $n = 2$, $s = 3$ Multiplicative Horn Property** (proved in Lean with standard
axioms): `AlgebraicGeometry.MultiplicativeHornProperty 2 3` holds unconditionally. -/
theorem multiplicativeHornProperty_two_three :
    AlgebraicGeometry.MultiplicativeHornProperty 2 3 :=
  AlgebraicGeometry.multiplicativeHornProperty_iff.mpr fun hα ↦
    (belkale_multiplicative_horn_su2_fin_three_iff hα).trans
      AlgebraicGeometry.quantumHornCondition_iff.symm

/-- Characterization of `AlgebraicGeometry.multiplicativeHornLocus 2 3` via coordinate-wise
membership in $\Delta(2)$ and `AlgebraicGeometry.quantumHornCondition`, proved in Lean with
standard axioms. -/
theorem mem_multiplicativeHornLocus_two_three_iff_quantumHornCondition {α : Fin 3 → Fin 2 → ℝ} :
    α ∈ AlgebraicGeometry.multiplicativeHornLocus 2 3 ↔
      (∀ j : Fin 3, α j ∈ Matrix.specialUnitaryAlcove 2) ∧
        AlgebraicGeometry.quantumHornCondition α := by
  rw [AlgebraicGeometry.mem_multiplicativeHornLocus_iff, AlgebraicGeometry.quantumHornCondition_iff]
  exact ⟨fun ⟨hα, hA⟩ ↦ ⟨hα, (belkale_multiplicative_horn_su2_fin_three_iff hα).mp hA⟩,
    fun ⟨hα, hq⟩ ↦ ⟨hα, (belkale_multiplicative_horn_su2_fin_three_iff hα).mpr hq⟩⟩

/-- Characterization of `AlgebraicGeometry.multiplicativeHornLocus 2 3` via coordinate-wise
membership in $\Delta(2)$ and membership of $(2\pi \alpha_{0,0}, 2\pi \alpha_{1,0},
2\pi \alpha_{2,0})$ in the Bohr–Sommerfeld tetrahedron $\Delta$, proved in Lean with standard
axioms. -/
theorem mem_multiplicativeHornLocus_two_three_iff {α : Fin 3 → Fin 2 → ℝ} :
    α ∈ AlgebraicGeometry.multiplicativeHornLocus 2 3 ↔
      (∀ j : Fin 3, α j ∈ Matrix.specialUnitaryAlcove 2) ∧
        (fun j : Fin 3 ↦ 2 * Real.pi * α j 0) ∈ bohrSommerfeldTetrahedron := by
  rw [mem_multiplicativeHornLocus_two_three_iff_quantumHornCondition]
  refine and_congr_right fun hα ↦ ?_
  have hfun : (fun j : Fin 3 ↦ Matrix.su2AlcoveVec (2 * Real.pi * α j 0)) = α :=
    funext fun j ↦ Matrix.su2AlcoveVec_two_mul_pi_mul_apply_zero (hα j).2.2
  rw [← quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron, hfun]

/-- For any real triple $\theta : \mathrm{Fin}\, 3 \to \mathbb{R}$, the alcove tuple
`fun j ↦ Matrix.su2AlcoveVec (θ j)` belongs to `AlgebraicGeometry.multiplicativeHornLocus 2 3` if
and only if $\theta \in \Delta$. -/
theorem su2AlcoveVec_mem_multiplicativeHornLocus_two_three_iff {θ : Fin 3 → ℝ} :
    (fun j : Fin 3 ↦ Matrix.su2AlcoveVec (θ j)) ∈
      AlgebraicGeometry.multiplicativeHornLocus 2 3 ↔
      θ ∈ bohrSommerfeldTetrahedron := by
  rw [mem_multiplicativeHornLocus_two_three_iff_quantumHornCondition,
    quantumHornCondition_su2AlcoveVec_iff_mem_bohrSommerfeldTetrahedron]
  exact ⟨fun h ↦ h.2, fun hθ ↦ ⟨fun j ↦ Matrix.su2AlcoveVec_mem_specialUnitaryAlcove_iff.mpr
    (mem_Icc_of_mem_bohrSommerfeldTetrahedron hθ j), hθ⟩⟩

/-- Topological homeomorphism $\Delta \simeq_{\mathrm{top}} \mathcal{H}(2, 3)$ between the
Bohr–Sommerfeld tetrahedron and the three-factor $\mathrm{SU}(2)$ multiplicative Horn locus, proved
under standard Lean axioms. -/
noncomputable def bohrSommerfeldHomeomorphMultiplicativeHornLocus :
    bohrSommerfeldTetrahedron ≃ₜ AlgebraicGeometry.multiplicativeHornLocus 2 3 where
  toFun θ := ⟨fun j ↦ Matrix.su2AlcoveVec (θ.1 j),
    su2AlcoveVec_mem_multiplicativeHornLocus_two_three_iff.mpr θ.2⟩
  invFun α := ⟨fun j ↦ 2 * Real.pi * α.1 j 0, (mem_multiplicativeHornLocus_two_three_iff.mp α.2).2⟩
  left_inv θ := Subtype.ext (funext fun j ↦ Matrix.two_mul_pi_mul_su2AlcoveVec_zero (θ.1 j))
  right_inv α := Subtype.ext (funext fun j ↦ Matrix.su2AlcoveVec_two_mul_pi_mul_apply_zero
    (Matrix.mem_specialUnitaryAlcove_iff.mp
      ((mem_multiplicativeHornLocus_two_three_iff.mp α.2).1 j)).2.2)
  continuous_toFun :=
    (continuous_pi fun j ↦ Matrix.continuous_su2AlcoveVec.comp
      ((continuous_apply j).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun j ↦ continuous_const.mul
      ((continuous_apply (0 : Fin 2)).comp ((continuous_apply j).comp
        continuous_subtype_val))).subtype_mk _

@[simp, grind =]
theorem bohrSommerfeldHomeomorphMultiplicativeHornLocus_apply
    (θ : bohrSommerfeldTetrahedron) (j : Fin 3) :
    (bohrSommerfeldHomeomorphMultiplicativeHornLocus θ : Fin 3 → Fin 2 → ℝ) j =
      Matrix.su2AlcoveVec (θ.1 j) :=
  (rfl)

@[simp, grind =]
theorem bohrSommerfeldHomeomorphMultiplicativeHornLocus_symm_apply
    (α : AlgebraicGeometry.multiplicativeHornLocus 2 3) (j : Fin 3) :
    (bohrSommerfeldHomeomorphMultiplicativeHornLocus.symm α : Fin 3 → ℝ) j =
      2 * Real.pi * α.1 j 0 :=
  (rfl)

/-- Topological homeomorphism $\mathcal{M} \simeq_{\mathrm{top}} \mathcal{H}(2, 3)$ between the
trinion $\mathrm{SU}(2)$-representation space and the three-factor $\mathrm{SU}(2)$ multiplicative
Horn locus, proved under standard Lean axioms. -/
noncomputable def repSpaceHomeomorphMultiplicativeHornLocus :
    RepSpace ≃ₜ AlgebraicGeometry.multiplicativeHornLocus 2 3 :=
  momentMapHomeomorph.trans bohrSommerfeldHomeomorphMultiplicativeHornLocus

@[simp, grind =]
theorem repSpaceHomeomorphMultiplicativeHornLocus_apply (x : RepSpace) (j : Fin 3) :
    (repSpaceHomeomorphMultiplicativeHornLocus x : Fin 3 → Fin 2 → ℝ) j =
      Matrix.su2AlcoveVec (momentMap x j) := by
  simp [repSpaceHomeomorphMultiplicativeHornLocus]

/-- Non-degenerate interior check: the quarter-turn alcove triple
`fun _ : Fin 3 ↦ Matrix.su2AlcoveVec (Real.pi / 2)` (corresponding to the irreducible
representation `Trinion.quarterTurnRep` at the interior point $(\pi/2, \pi/2, \pi/2) \in
\mathrm{int}(\Delta)$) belongs to `AlgebraicGeometry.multiplicativeHornLocus 2 3`. -/
theorem su2AlcoveVec_pi_div_two_mem_multiplicativeHornLocus :
    (fun _ : Fin 3 ↦ Matrix.su2AlcoveVec (Real.pi / 2)) ∈
      AlgebraicGeometry.multiplicativeHornLocus 2 3 := by
  rw [su2AlcoveVec_mem_multiplicativeHornLocus_two_three_iff, mem_bohrSommerfeldTetrahedron_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Trinion

end Papers.arxiv_2506_16681

end
