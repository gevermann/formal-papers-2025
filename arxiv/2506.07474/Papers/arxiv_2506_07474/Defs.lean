module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Modular
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Shared Definitions for Scattering Geodesics on the Modular Surface

This module defines the geometric, combinatorial, and probabilistic objects appearing throughout
Sudhir Pujahari and Punya Plaban Satpathy, *"Erdős-Kac type theorem for the number of scattering
geodesics on modular surface"* (`arXiv:2506.07474`):

* the $[0, 1]$-shifted fundamental domain $\mathcal{F}$, the modular surface
  $\mathcal{M} = \mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$, its projection
  $\pi : \mathbb{H} \to \mathcal{M}$, compact core $\mathcal{M}_c^{T_0}$, and cusp neighborhood
  $\mathcal{M}_\infty^{T_0}$;
* the residue sets $I_q$, $S_q$, $C_q$, $C_q^*$, rational classes $\mathcal{G}_q$, their disjoint
  union $\mathcal{G} = \bigsqcup_{q \ge 1} \mathcal{G}_q$, the counting functions $s_q = |S_q|$
  (with $s_1 = 1$) and $n_q = (\varphi(q) + s_q) / 2$;
* the standard normal cumulative distribution function $\Phi(a) =
  \frac{1}{\sqrt{2\pi}} \int_{-\infty}^a e^{-y^2/2}\,dy$ and its identification with
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a`.

## Main declarations

- `Papers.arxiv_2506_07474.fundamentalDomain`, `Papers.arxiv_2506_07474.ModularSurface`,
  `Papers.arxiv_2506_07474.modularProj`, `Papers.arxiv_2506_07474.compactCore`,
  `Papers.arxiv_2506_07474.cuspNeighborhood`
- `Papers.arxiv_2506_07474.coprimeResidues`, `Papers.arxiv_2506_07474.negOneSqResidues`,
  `Papers.arxiv_2506_07474.negOneSqCount`, `Papers.arxiv_2506_07474.negOneInv`,
  `Papers.arxiv_2506_07474.pairedResidues`, `Papers.arxiv_2506_07474.minPairedResidues`,
  `Papers.arxiv_2506_07474.rationalClass`, `Papers.arxiv_2506_07474.scatteringRationals`,
  `Papers.arxiv_2506_07474.scatteringGeodesicCount`
- `Papers.arxiv_2506_07474.stdNormalCdf`, `Papers.arxiv_2506_07474.stdNormalCdf_eq_cdf_gaussian`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Sections 1.1–1.2 (lines 150–326):
- Fundamental domain $\mathcal{F}$, modular surface $\mathcal{M}$, compact core
  $\mathcal{M}_c^{T_0}$, and cusp neighborhood $\mathcal{M}_\infty^{T_0}$ (lines 159–223).
- Sets $I_q$, $S_q$ (`\eqref{sq}`), $s_q$, $y_{p,q}$, $C_q$, $C_q^*$ (`\eqref{c*q}`),
  $\mathcal{G}_q$, $\mathcal{G}$ (`\eqref{G}`), and $n_q$ (lines 248–313).
- Standard normal cumulative distribution function $\Phi(a)$ (lines 325, 449).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07474

open MeasureTheory ProbabilityTheory Set UpperHalfPlane
open scoped MatrixGroups Modular

/-! ### Modular Surface, Shifted Fundamental Domain, and Cusp Decomposition -/

/-- The $[0, 1]$-shifted fundamental domain
$\mathcal{F} = \{z \in \mathbb{H} \mid 0 \le \Re(z) \le 1,\ |z| \ge 1,\ |z - 1| \ge 1\}$
for the action of $\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{H}$. -/
def fundamentalDomain : Set ℍ :=
  {z : ℍ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ Complex.normSq (z : ℂ) ∧ 1 ≤ Complex.normSq ((z : ℂ) - 1)}

/-- Definitional unfolding of `fundamentalDomain`. -/
lemma fundamentalDomain_def :
    fundamentalDomain =
      {z : ℍ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ Complex.normSq (z : ℂ) ∧
        1 ≤ Complex.normSq ((z : ℂ) - 1)} := rfl

/-- Membership characterization for `fundamentalDomain`. -/
@[simp]
lemma mem_fundamentalDomain_iff {z : ℍ} :
    z ∈ fundamentalDomain ↔
      0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ Complex.normSq (z : ℂ) ∧ 1 ≤ Complex.normSq ((z : ℂ) - 1) :=
  Iff.rfl

/-- The modular surface $\mathcal{M} = \mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$. -/
abbrev ModularSurface : Type :=
  MulAction.orbitRel.Quotient SL(2, ℤ) ℍ

/-- The canonical projection $\pi : \mathbb{H} \to \mathcal{M}$. -/
noncomputable def modularProj : ℍ → ModularSurface :=
  Quotient.mk''

/-- Definitional unfolding of `modularProj`. -/
lemma modularProj_def (z : ℍ) : modularProj z = Quotient.mk'' z := rfl

/-- Two points of $\mathbb{H}$ have the same projection in $\mathcal{M}$ iff they lie in the
same $\mathrm{SL}_2(\mathbb{Z})$-orbit. -/
lemma modularProj_eq_iff {z w : ℍ} :
    modularProj z = modularProj w ↔ ∃ g : SL(2, ℤ), g • w = z :=
  Quotient.eq''

/-- Action invariance of `modularProj`. -/
lemma modularProj_smul (g : SL(2, ℤ)) (z : ℍ) : modularProj (g • z) = modularProj z :=
  modularProj_eq_iff.mpr ⟨g, rfl⟩

/-- The compact core $\mathcal{M}_c^{T_0} := \pi(\mathcal{F} \cap \{\Im(z) \le T_0\})$. -/
noncomputable def compactCore (T₀ : ℝ) : Set ModularSurface :=
  modularProj '' {z : ℍ | z ∈ fundamentalDomain ∧ z.im ≤ T₀}

/-- Definitional unfolding of `compactCore`. -/
lemma compactCore_def (T₀ : ℝ) :
    compactCore T₀ = modularProj '' {z : ℍ | z ∈ fundamentalDomain ∧ z.im ≤ T₀} := rfl

/-- The open cusp neighborhood $\mathcal{M}_\infty^{T_0} := \pi(\mathcal{F} \cap \{\Im(z) > T_0\})$.
-/
noncomputable def cuspNeighborhood (T₀ : ℝ) : Set ModularSurface :=
  modularProj '' {z : ℍ | z ∈ fundamentalDomain ∧ T₀ < z.im}

/-- Definitional unfolding of `cuspNeighborhood`. -/
lemma cuspNeighborhood_def (T₀ : ℝ) :
    cuspNeighborhood T₀ = modularProj '' {z : ℍ | z ∈ fundamentalDomain ∧ T₀ < z.im} := rfl

/-! ### Combinatorial Residue Sets and Scattering Rational Classes -/

/-- The finite set $I_q = \{p \in \mathbb{N} \mid 1 \le p < q,\ \gcd(p, q) = 1\}$. -/
def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter (fun p ↦ Nat.Coprime p q)

/-- Definitional unfolding of `coprimeResidues`. -/
lemma coprimeResidues_def (q : ℕ) :
    coprimeResidues q = (Finset.Ico 1 q).filter (fun p ↦ Nat.Coprime p q) := rfl

/-- Membership characterization for `coprimeResidues`. -/
@[simp]
lemma mem_coprimeResidues_iff {q p : ℕ} :
    p ∈ coprimeResidues q ↔ 1 ≤ p ∧ p < q ∧ Nat.Coprime p q := by
  simp [coprimeResidues_def, and_assoc]

/-- For $q \ge 2$, $|I_q| = \varphi(q)$. -/
theorem card_coprimeResidues {q : ℕ} (hq : 2 ≤ q) : (coprimeResidues q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext p
  simp only [mem_coprimeResidues_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hpq, hcop⟩
    exact ⟨hpq, hcop.symm⟩
  · rintro ⟨hpq, hcop⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_right] at hcop
      omega
    exact ⟨Nat.pos_of_ne_zero hp0, hpq, hcop.symm⟩

/-- The finite set $S_q = \{p \in \mathbb{N} \mid 1 \le p < q,\ p^2 \equiv -1 \pmod q\}$. -/
def negOneSqResidues (q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter (fun p ↦ (p ^ 2 + 1) % q = 0)

/-- Definitional unfolding of `negOneSqResidues`. -/
lemma negOneSqResidues_def (q : ℕ) :
    negOneSqResidues q = (Finset.Ico 1 q).filter (fun p ↦ (p ^ 2 + 1) % q = 0) := rfl

/-- Membership characterization for `negOneSqResidues`. -/
@[simp]
lemma mem_negOneSqResidues_iff {q p : ℕ} :
    p ∈ negOneSqResidues q ↔ 1 ≤ p ∧ p < q ∧ q ∣ p ^ 2 + 1 := by
  simp [negOneSqResidues_def, Nat.dvd_iff_mod_eq_zero, and_assoc]

/-- Every element of $S_q$ belongs to $I_q$. -/
theorem negOneSqResidues_subset_coprimeResidues (q : ℕ) :
    negOneSqResidues q ⊆ coprimeResidues q := by
  intro p hp
  rcases mem_negOneSqResidues_iff.mp hp with ⟨h1, hlt, hdvd⟩
  refine mem_coprimeResidues_iff.mpr ⟨h1, hlt, ?_⟩
  rcases hdvd with ⟨k, hk⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd : Nat.gcd p q ∣ 1 := by
    have h1' : Nat.gcd p q ∣ p ^ 2 := dvd_trans (Nat.gcd_dvd_left p q) (dvd_pow_self p two_ne_zero)
    have h2' : Nat.gcd p q ∣ p ^ 2 + 1 := by
      rw [hk]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) k
    exact (Nat.dvd_add_right h1').mp h2'
  exact Nat.eq_one_of_dvd_one hd

/-- The arithmetic function $s_q$: $s_1 = 1$, and $s_q = |S_q|$ for $q \ge 2$ ($s_0 = 0$). -/
def negOneSqCount (q : ℕ) : ℕ :=
  if q = 0 then 0 else if q = 1 then 1 else (negOneSqResidues q).card

/-- Definitional unfolding of `negOneSqCount`. -/
lemma negOneSqCount_def (q : ℕ) :
    negOneSqCount q = if q = 0 then 0 else if q = 1 then 1 else (negOneSqResidues q).card := rfl

/-- Normalization $s_0 = 0$. -/
@[simp]
lemma negOneSqCount_zero : negOneSqCount 0 = 0 := rfl

/-- Normalization $s_1 = 1$. -/
@[simp]
lemma negOneSqCount_one : negOneSqCount 1 = 1 := rfl

/-- For $q \ge 2$, $s_q = |S_q|$. -/
lemma negOneSqCount_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    negOneSqCount q = (negOneSqResidues q).card := by
  rw [negOneSqCount_def]
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  simp [h0, h1]

/-- The unique representative $y_{p,q} \in \{0, \dots, q - 1\}$ with $p y_{p,q} \equiv -1 \pmod q$
for $\gcd(p, q) = 1$, realized via the inverse in `ZMod q`. -/
def negOneInv (q p : ℕ) : ℕ :=
  ((-((p : ZMod q)⁻¹) : ZMod q)).val

/-- Definitional unfolding of `negOneInv`. -/
lemma negOneInv_def (q p : ℕ) : negOneInv q p = ((-((p : ZMod q)⁻¹) : ZMod q)).val := rfl

/-- For $q \ge 2$ and $p \in I_q$, `negOneInv q p` lies in $I_q$ and satisfies
$q \mid p \cdot y_{p,q} + 1$. -/
theorem negOneInv_mem_and_dvd {q p : ℕ} (hq : 2 ≤ q) (hp : p ∈ coprimeResidues q) :
    negOneInv q p ∈ coprimeResidues q ∧ q ∣ p * negOneInv q p + 1 := by
  have : NeZero q := ⟨by omega⟩
  rcases mem_coprimeResidues_iff.mp hp with ⟨_, _, hcop⟩
  have hz : (p : ZMod q) * (negOneInv q p : ZMod q) + 1 = 0 := by
    rw [negOneInv_def, ZMod.natCast_zmod_val, mul_neg, ZMod.mul_inv_of_unit _
      (ZMod.isUnit_iff_coprime p q |>.mpr hcop), neg_add_cancel]
  have hdvd : q ∣ p * negOneInv q p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hz
  have hlt : negOneInv q p < q := ZMod.val_lt _
  have hpos : 1 ≤ negOneInv q p := by
    by_contra h0
    have hy0 : negOneInv q p = 0 := by omega
    rw [hy0, mul_zero, zero_add] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
  have hcop_y : Nat.Coprime (negOneInv q p) q := by
    rcases hdvd with ⟨k, hk⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1' : Nat.gcd (negOneInv q p) q ∣ p * negOneInv q p :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) p
    have h2' : Nat.gcd (negOneInv q p) q ∣ p * negOneInv q p + 1 := by
      rw [hk]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) k
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1').mp h2')
  exact ⟨mem_coprimeResidues_iff.mpr ⟨hpos, hlt, hcop_y⟩, hdvd⟩

/-- Uniqueness of $y \in I_q$ solving $q \mid p y + 1$. -/
theorem eq_negOneInv_of_dvd {q p y : ℕ} (hq : 2 ≤ q) (hp : p ∈ coprimeResidues q)
    (hy : y < q) (hdvd : q ∣ p * y + 1) : y = negOneInv q p := by
  have : NeZero q := ⟨by omega⟩
  rcases mem_coprimeResidues_iff.mp hp with ⟨_, _, hcop⟩
  have hunit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  have hz : (p : ZMod q) * (y : ZMod q) = -1 := by
    have h0 : ((p * y + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hyz : (y : ZMod q) = -((p : ZMod q)⁻¹) := by
    calc (y : ZMod q) = (p : ZMod q)⁻¹ * ((p : ZMod q) * (y : ZMod q)) := by
            rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]
      _ = (p : ZMod q)⁻¹ * (-1) := by rw [hz]
      _ = -((p : ZMod q)⁻¹) := by ring
  rw [negOneInv_def, ← hyz, ZMod.val_natCast, Nat.mod_eq_of_lt hy]

/-- Involution property $y_{y_{p,q}, q} = p$ on $I_q$. -/
theorem negOneInv_involutive {q p : ℕ} (hq : 2 ≤ q) (hp : p ∈ coprimeResidues q) :
    negOneInv q (negOneInv q p) = p := by
  obtain ⟨hy_mem, hdvd⟩ := negOneInv_mem_and_dvd hq hp
  rw [mul_comm] at hdvd
  exact (eq_negOneInv_of_dvd hq hy_mem (mem_coprimeResidues_iff.mp hp).2.1 hdvd).symm

/-- Fixed points of $p \mapsto y_{p,q}$ in $I_q$ are precisely $S_q$. -/
theorem negOneInv_eq_self_iff {q p : ℕ} (hq : 2 ≤ q) (hp : p ∈ coprimeResidues q) :
    negOneInv q p = p ↔ p ∈ negOneSqResidues q := by
  rcases mem_coprimeResidues_iff.mp hp with ⟨h1, hlt, _⟩
  constructor
  · intro heq
    have hdvd := (negOneInv_mem_and_dvd hq hp).2
    rw [heq, ← sq] at hdvd
    exact mem_negOneSqResidues_iff.mpr ⟨h1, hlt, hdvd⟩
  · intro hS
    have hdvd := (mem_negOneSqResidues_iff.mp hS).2.2
    rw [sq] at hdvd
    exact (eq_negOneInv_of_dvd hq hp hlt hdvd).symm

/-- The set $C_q = \{p \in I_q \mid p \neq y_{p,q}\}$ of non-self-paired coprime residues. -/
def pairedResidues (q : ℕ) : Finset ℕ :=
  (coprimeResidues q).filter (fun p ↦ p ≠ negOneInv q p)

/-- Definitional unfolding of `pairedResidues`. -/
lemma pairedResidues_def (q : ℕ) :
    pairedResidues q = (coprimeResidues q).filter (fun p ↦ p ≠ negOneInv q p) := rfl

/-- The set $C_q^* = \{p \in I_q \mid p < y_{p,q}\}$ of minimal representatives of unordered pairs
$\{p_1, p_2\}$ in $C_q$. -/
def minPairedResidues (q : ℕ) : Finset ℕ :=
  (coprimeResidues q).filter (fun p ↦ p < negOneInv q p)

/-- Definitional unfolding of `minPairedResidues`. -/
lemma minPairedResidues_def (q : ℕ) :
    minPairedResidues q = (coprimeResidues q).filter (fun p ↦ p < negOneInv q p) := rfl

/-- Cardinality relation $2 |C_q^*| + s_q = \varphi(q)$ for $q \ge 2$. -/
theorem two_mul_card_minPairedResidues_add_negOneSqCount {q : ℕ} (hq : 2 ≤ q) :
    2 * (minPairedResidues q).card + negOneSqCount q = Nat.totient q := by
  rw [negOneSqCount_of_two_le hq, ← card_coprimeResidues hq]
  let high := (coprimeResidues q).filter (fun p ↦ negOneInv q p < p)
  have hbij : (minPairedResidues q).card = high.card := by
    refine Finset.card_bij (fun p _ ↦ negOneInv q p) ?_ ?_ ?_
    · intro p hp
      simp only [minPairedResidues_def, Finset.mem_filter] at hp
      have hmem := (negOneInv_mem_and_dvd hq hp.1).1
      have hinv := negOneInv_involutive hq hp.1
      simp only [high, Finset.mem_filter]
      exact ⟨hmem, hinv.symm ▸ hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [minPairedResidues_def, Finset.mem_filter] at hp₁ hp₂
      have h1 := negOneInv_involutive hq hp₁.1
      have h2 := negOneInv_involutive hq hp₂.1
      rw [← h1, ← h2, heq]
    · intro p hp
      simp only [high, Finset.mem_filter] at hp
      refine ⟨negOneInv q p, ?_, negOneInv_involutive hq hp.1⟩
      simp only [minPairedResidues_def, Finset.mem_filter]
      exact ⟨(negOneInv_mem_and_dvd hq hp.1).1, by rw [negOneInv_involutive hq hp.1]; exact hp.2⟩
  have hdisj1 : Disjoint (minPairedResidues q) high := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [minPairedResidues_def, high, Finset.mem_filter] at hp1 hp2
    omega
  have hdisj2 : Disjoint (minPairedResidues q ∪ high) (negOneSqResidues q) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hcop := negOneSqResidues_subset_coprimeResidues q hp2
    have heq := (negOneInv_eq_self_iff hq hcop).mpr hp2
    simp only [Finset.mem_union, minPairedResidues_def, high, Finset.mem_filter] at hp1
    rcases hp1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have hunion : (minPairedResidues q ∪ high) ∪ negOneSqResidues q = coprimeResidues q := by
    ext p
    simp only [Finset.mem_union, minPairedResidues_def, high, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | hpS)
      · exact hp
      · exact hp
      · exact negOneSqResidues_subset_coprimeResidues q hpS
    · intro hp
      rcases lt_trichotomy p (negOneInv q p) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hp, hlt⟩)
      · exact Or.inr ((negOneInv_eq_self_iff hq hp).mp heq.symm)
      · exact Or.inl (Or.inr ⟨hp, hgt⟩)
  have hcard : (minPairedResidues q).card + high.card + (negOneSqResidues q).card =
      (coprimeResidues q).card := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
  omega

/-- Parity: $\varphi(q) + s_q$ is always even for $q \ge 1$. -/
theorem even_totient_add_negOneSqCount {q : ℕ} (hq : 1 ≤ q) :
    Even (Nat.totient q + negOneSqCount q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · exact ⟨1, by decide⟩
  · have h := two_mul_card_minPairedResidues_add_negOneSqCount (by omega : 2 ≤ q)
    exact ⟨(minPairedResidues q).card + negOneSqCount q, by omega⟩

/-- The scattering geodesic multiplicity $n_q := (\varphi(q) + s_q) / 2$. -/
def scatteringGeodesicCount (q : ℕ) : ℕ :=
  (Nat.totient q + negOneSqCount q) / 2

/-- Definitional unfolding of `scatteringGeodesicCount`. -/
lemma scatteringGeodesicCount_def (q : ℕ) :
    scatteringGeodesicCount q = (Nat.totient q + negOneSqCount q) / 2 := rfl

/-- Exact doubling identity $2 n_q = \varphi(q) + s_q$ for $q \ge 1$. -/
theorem two_mul_scatteringGeodesicCount {q : ℕ} (hq : 1 ≤ q) :
    2 * scatteringGeodesicCount q = Nat.totient q + negOneSqCount q := by
  obtain ⟨k, hk⟩ := even_totient_add_negOneSqCount hq
  rw [scatteringGeodesicCount_def, hk]
  omega

/-- The rational class $\mathcal{G}_q \subset [0, 1) \cap \mathbb{Q}$: $\mathcal{G}_1 = \{0\}$ and
$\mathcal{G}_q = \{p / q \mid p \in C_q^* \sqcup S_q\}$ for $q \ge 2$ ($\mathcal{G}_0 = \emptyset$).
-/
def rationalClass (q : ℕ) : Finset ℚ :=
  if q = 0 then ∅
  else if q = 1 then {0}
  else (minPairedResidues q ∪ negOneSqResidues q).image (fun p : ℕ ↦ (p : ℚ) / (q : ℚ))

/-- Definitional unfolding of `rationalClass`. -/
lemma rationalClass_def (q : ℕ) :
    rationalClass q =
      if q = 0 then ∅
      else if q = 1 then {0}
      else (minPairedResidues q ∪ negOneSqResidues q).image (fun p : ℕ ↦ (p : ℚ) / (q : ℚ)) := rfl

/-- Cardinality formula $|\mathcal{G}_q| = n_q = (\varphi(q) + s_q) / 2$ for every $q \ge 1$. -/
theorem card_rationalClass {q : ℕ} (hq : 1 ≤ q) :
    (rationalClass q).card = scatteringGeodesicCount q := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [rationalClass_def, scatteringGeodesicCount_def]
  · have hq2' : 2 ≤ q := by omega
    have hq0 : q ≠ 0 := by omega
    have hq1 : q ≠ 1 := by omega
    rw [rationalClass_def, ite_eq_right (fun h ↦ absurd h hq0),
      ite_eq_right (fun h ↦ absurd h hq1)]
    have hinj : Function.Injective (fun p : ℕ ↦ (p : ℚ) / (q : ℚ)) := by
      intro a b hab
      have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have hcast : (a : ℚ) = (b : ℚ) := by rwa [div_left_inj₀ hq0'] at hab
      exact Nat.cast_injective hcast
    rw [Finset.card_image_of_injective _ hinj]
    have hdisj : Disjoint (minPairedResidues q) (negOneSqResidues q) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [minPairedResidues_def, Finset.mem_filter] at hp1
      have heq := (negOneInv_eq_self_iff hq2' hp1.1).mpr hp2
      omega
    rw [Finset.card_union_of_disjoint hdisj]
    have htot := two_mul_card_minPairedResidues_add_negOneSqCount hq2'
    have hn := two_mul_scatteringGeodesicCount hq
    rw [negOneSqCount_of_two_le hq2'] at htot hn
    omega

/-- Every rational in $\mathcal{G}_q$ has reduced denominator $q$ (for $q \ge 1$). -/
theorem den_eq_of_mem_rationalClass {q : ℕ} (hq : 1 ≤ q) {w : ℚ} (hw : w ∈ rationalClass q) :
    w.den = q := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [rationalClass_def, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hw
    rw [hw]; rfl
  · have hq0 : q ≠ 0 := by omega
    have hq1 : q ≠ 1 := by omega
    rw [rationalClass_def, ite_eq_right (fun h ↦ absurd h hq0),
      ite_eq_right (fun h ↦ absurd h hq1), Finset.mem_image] at hw
    rcases hw with ⟨p, hp, rfl⟩
    have hcop : Nat.Coprime p q := by
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (mem_coprimeResidues_iff.mp (Finset.mem_filter.mp hp1).1).2.2
      · exact (mem_coprimeResidues_iff.mp (negOneSqResidues_subset_coprimeResidues q hp2)).2.2
    set r : ℚ := (p : ℚ) / (q : ℚ)
    have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
    have hr_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
    have hmul_rat : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
      have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have h1 : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := r.num_div_den
      field_simp [hden0, hq0'] at h1
      linarith
    have hmul_int : r.num * (q : ℤ) = (p : ℤ) * (r.den : ℤ) := by exact_mod_cast hmul_rat
    have hmul_nat : r.num.natAbs * q = p * r.den := by
      have h1 : ((r.num.natAbs * q : ℕ) : ℤ) = ((p * r.den : ℕ) : ℤ) := by
        push_cast
        rw [abs_of_nonneg hr_num_nonneg]
        exact hmul_int
      exact_mod_cast h1
    have h1 : q ∣ r.den :=
      hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by linarith⟩
    have h2 : r.den ∣ q :=
      r.reduced.symm.dvd_of_dvd_mul_left ⟨p, by linarith⟩
    exact Nat.dvd_antisymm h2 h1

/-- The classes $\mathcal{G}_q$ ($q \ge 1$) are pairwise disjoint. -/
theorem pairwiseDisjoint_rationalClass :
    Pairwise (fun q₁ q₂ : {q : ℕ // 1 ≤ q} ↦ Disjoint (rationalClass q₁.1) (rationalClass q₂.1)) :=
  by
  intro q₁ q₂ hne
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := den_eq_of_mem_rationalClass q₁.2 hw₁
  have h2 := den_eq_of_mem_rationalClass q₂.2 hw₂
  exact hne (Subtype.ext (h1.symm.trans h2))

/-- The set $\mathcal{G} = \bigsqcup_{q=1}^\infty \mathcal{G}_q \subset [0, 1) \cap \mathbb{Q}$. -/
def scatteringRationals : Set ℚ :=
  ⋃ q : {q : ℕ // 1 ≤ q}, (rationalClass q.1 : Set ℚ)

/-- Definitional unfolding of `scatteringRationals`. -/
lemma scatteringRationals_def :
    scatteringRationals = ⋃ q : {q : ℕ // 1 ≤ q}, (rationalClass q.1 : Set ℚ) := rfl

/-! ### Standard Normal Cumulative Distribution Function -/

/-- The standard normal cumulative distribution function
$\Phi(a) := \frac{1}{\sqrt{2\pi}} \int_{-\infty}^a e^{-y^2 / 2}\,dy$. -/
noncomputable def stdNormalCdf (a : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y in Set.Iic a, Real.exp (-(y ^ 2) / 2)

/-- Definitional unfolding of `stdNormalCdf`. -/
lemma stdNormalCdf_def (a : ℝ) :
    stdNormalCdf a = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y in Set.Iic a, Real.exp (-(y ^ 2) / 2) := rfl

/-- Identification of $\Phi(a)$ with Mathlib's canonical
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a`. -/
theorem stdNormalCdf_eq_cdf_gaussian (a : ℝ) :
    stdNormalCdf a = cdf (gaussianReal 0 1) a := by
  rw [stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero a,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero a,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  simp [ProbabilityTheory.gaussianPDFReal_def]

end Papers.arxiv_2506_07474
