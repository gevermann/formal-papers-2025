module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.MarkerRegions
public import Papers.arxiv_2502_00598.GeneralPackages
public import Papers.arxiv_2502_00598.StrongMarkerZn

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Generator Strong Markers in $\mathbb{Z}^n$, $\delta$-Cores, and Region Refinements

Formalizes three ingredients of Section 6 of `main.tex`:
1. General-generator strong marker theorem in $\mathbb{Z}^n$ (`thm_strongZngen`,
   `thm_strongZngen_of_sideLen`, `exists_witness_thm_strongZngen`).
2. The $\delta$-core $C_\delta$ (`deltaCoreSet`, `deltaCoreRect`) and slanted hitting lemma
   (`lem_hit`, `exists_witness_lem_hit`).
3. Region refinement $F$ of $E_\Delta$ (`refineRegionMap`) and the upper-face union $X$
   (`upperFaceUnion`, `exists_witness_upperFaceUnion`).

## Main declarations

- `Arxiv250200598.thm_strongZngen`, `Arxiv250200598.thm_strongZngen_of_sideLen`,
  `Arxiv250200598.exists_witness_thm_strongZngen`.
- `Arxiv250200598.deltaCoreSet`, `Arxiv250200598.mem_deltaCoreSet_iff_bounds`,
  `Arxiv250200598.mem_deltaCoreSet_iff_orbitDist`, `Arxiv250200598.isClopen_deltaCoreSet`,
  `Arxiv250200598.deltaCoreSet_anti`, `Arxiv250200598.deltaCoreRect`,
  `Arxiv250200598.deltaExt_deltaCoreRect`, `Arxiv250200598.mem_deltaCoreRect_iff_freeShift`,
  `Arxiv250200598.lem_hit`, `Arxiv250200598.exists_witness_lem_hit`.
- `Arxiv250200598.refineRegionMap`, `Arxiv250200598.isLocallyConstant_refineRegionMap`,
  `Arxiv250200598.zero_mem_refineRegionMap`, `Arxiv250200598.refineRegionMap_sideCard`,
  `Arxiv250200598.refineRegionMap_shift`, `Arxiv250200598.refineRegionMap_subset`.
- `Arxiv250200598.upperFaceUnion`, `Arxiv250200598.isClopen_upperFaceUnion`,
  `Arxiv250200598.upperFaceUnion_closed_under_refined`,
  `Arxiv250200598.orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet`,
  `Arxiv250200598.exists_shift_mem_upperFaceUnion`, `Arxiv250200598.exists_witness_upperFaceUnion`.

## Source correspondence

- `main.tex`:
  - `\label{thm:strongZngen}` (Section 6.1): `thm_strongZngen`, `thm_strongZngen_of_sideLen`.
  - Section 6.3 $C_\delta$ and `\label{lem:hit}`: `deltaCoreSet`, `mem_deltaCoreSet_iff_bounds`,
    `mem_deltaCoreSet_iff_orbitDist`, `isClopen_deltaCoreSet`, `deltaCoreSet_anti`,
    `deltaCoreRect`, `lem_hit`.
  - Section 6.3 refinement $F$ and upper-face union $X$: `refineRegionMap`, `upperFaceUnion`,
    `isClopen_upperFaceUnion`, `upperFaceUnion_closed_under_refined`,
    `orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet`, `exists_shift_mem_upperFaceUnion`.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive

section StrongZnGenTheorem

private lemma exists_mul_shift_mem_of_sideCard {n : ℕ} {i : Fin n} {Q : GenIntRect n}
    {x : Fin n → ℤ} {a₀ α : ℤ} (hα : α ≠ 0) (hxQ : x + a₀ • stdBasisVec n i ∈ Q.toSet)
    (hcard : α.natAbs ≤ Q.sideCard i) :
    ∃ a : ℤ, x + (a * α) • stdBasisVec n i ∈ Q.toSet := by
  let A : ℤ := (α.natAbs : ℤ)
  have hA_pos : 0 < A := by dsimp only [A]; have := Int.natAbs_pos.mpr hα; omega
  let L : ℤ := Q.lower i; let r : ℤ := (x i - L) % A
  have hr_nn := Int.emod_nonneg (x i - L) (ne_of_gt hA_pos)
  have hr_lt := Int.emod_lt_of_pos (x i - L) hA_pos
  have hQ_cast := Q.natCast_sideCard i
  obtain ⟨a, ha⟩ := Int.natAbs_dvd.mp (⟨-((x i - L) / A), by
    dsimp only [r]; rw [Int.emod_def]; ring⟩ : A ∣ (L + r) - x i)
  refine ⟨a, fun k ↦ ?_⟩
  by_cases hki : k = i
  · subst hki; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
    have ha' : a * α = (L + r) - x k := by linarith
    dsimp only [A, L, r] at hr_nn hr_lt ha'; omega
  · simpa [stdBasisVec_ne hki] using hxQ k

/-- General-generator strong marker theorem in $\mathbb{Z}^n$ (cardinality version): for all
$n, d_0 \ge 1$ and nonzero step integers $\alpha_{i,j}$, there exists $D_0 \ge 1$ such that every
generalized $n$-dimensional rectangle $R$ with `R.sideCard k ≥ D₀` in every coordinate $k$ contains
a $d_0$-separated finite marker set $M$ meeting every $(\alpha_{i,j} \mathbf{e}_i)$-line through
$R$. -/
theorem thm_strongZngen {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin n) (j : Fin (m i)), α i j ≠ 0) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ R : GenIntRect n, (∀ k : Fin n, D₀ ≤ R.sideCard k) →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d₀ ≤ intLInfDist x y) ∧
        (∀ (i : Fin n) (j : Fin (m i)), ∀ x ∈ R.toSet,
          ∃ a : ℤ, x + (a * α i j) • stdBasisVec n i ∈ M) := by
  classical
  let req : Fin n → ℕ := fun i ↦ max d₀ (genMultiDirHeight n d₀ (α i))
  have hreq : ∀ i : Fin n, 1 ≤ req i := fun i ↦ hd₀.trans (le_max_left _ _)
  let baseD := Finset.univ.sup req; let d := strongZnDSeq n baseD; let N := strongZnNSeq n
  let D₀ := 4 * N (n - 1) * d ⟨0, hn⟩
  have hb : 1 ≤ baseD :=
    le_trans (hreq ⟨0, hn⟩) (Finset.le_sup (f := req) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hD₀ : 1 ≤ D₀ := by
    have := one_le_strongZnNSeq n (n - 1); have := one_le_strongZnDSeq hn hb ⟨0, hn⟩
    dsimp only [D₀]; nlinarith
  have hd₀_le_d : ∀ i : Fin n, d₀ ≤ d i := fun i ↦
    ((le_max_left d₀ (genMultiDirHeight n d₀ (α i))).trans
      (Finset.le_sup (f := req) (Finset.mem_univ i))).trans (baseD_lt_strongZnDSeq hn hb i).le
  refine ⟨D₀, hD₀, fun R hR ↦ ?_⟩
  obtain ⟨P, hcov, hsub, hsep_same, hsep_diff, _, _⟩ := exists_strongZn_packages hn req hreq R hR
  have hM_ex : ∀ (i : Fin n) (Q : P i), ∃ M_Q : Finset (Fin n → ℤ),
      (M_Q : Set (Fin n → ℤ)) ⊆ Q.1.toSet ∧
      (∀ x ∈ M_Q, ∀ y ∈ M_Q, x ≠ y → d₀ ≤ intLInfDist x y) ∧
      (∀ j : Fin (m i), ∀ x ∈ Q.1.toSet, ∃ a : ℤ, x + a • (α i j • stdBasisVec n i) ∈ M_Q) :=
    fun i Q ↦ lem_1directiongenmultiple_of_sideCard hd₀ (α i) (hα i) i Q.1
      ((le_max_right d₀ (genMultiDirHeight n d₀ (α i))).trans (hsub i Q.1 Q.2).2.1)
  let M_Q : (i : Fin n) → P i → Finset (Fin n → ℤ) := fun i Q ↦ (hM_ex i Q).choose
  let M := Finset.univ.biUnion fun i : Fin n ↦ (P i).attach.biUnion (M_Q i)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, M, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_attach, Subtype.exists] at hx
    obtain ⟨i, Q, hQ, hxM⟩ := hx
    exact (hsub i Q hQ).1 ((hM_ex i ⟨Q, hQ⟩).choose_spec.1 hxM)
  · intro x hx y hy hne
    simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_attach,
      Subtype.exists] at hx hy
    obtain ⟨i₁, Q₁, hQ₁, hxM⟩ := hx; obtain ⟨i₂, Q₂, hQ₂, hyM⟩ := hy
    have hxQ := (hM_ex i₁ ⟨Q₁, hQ₁⟩).choose_spec.1 hxM
    have hyQ := (hM_ex i₂ ⟨Q₂, hQ₂⟩).choose_spec.1 hyM
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hsep := hsep_diff i₁ i₂ hlt Q₁ hQ₁ Q₂ hQ₂; rw [setLInfDist_symm] at hsep
      exact (hd₀_le_d i₂).trans (le_setLInfDist_iff.mp hsep x hxQ y hyQ)
    · by_cases hQQ : Q₁ = Q₂
      · subst hQQ; exact (hM_ex i₁ ⟨Q₁, hQ₁⟩).choose_spec.2.1 x hxM y hyM hne
      · exact (hd₀_le_d i₁).trans
          (le_setLInfDist_iff.mp (hsep_same i₁ Q₁ hQ₁ Q₂ hQ₂ hQQ) x hxQ y hyQ)
    · exact (hd₀_le_d i₁).trans
        (le_setLInfDist_iff.mp (hsep_diff i₂ i₁ hgt Q₂ hQ₂ Q₁ hQ₁) x hxQ y hyQ)
  · intro i j x hxR
    obtain ⟨Q, hQ, a₀, ha₀Q⟩ := hcov i x hxR
    have hcard_ij : (α i j).natAbs ≤ Q.sideCard i := by
      have hm_ne : m i ≠ 0 := by have := j.isLt; omega
      have h1 := natAbs_le_genDirHeight hn hd₀ (hα i j)
      have h2 : genDirHeight n d₀ (α i j) ≤ genMultiDirHeight n d₀ (α i) := by
        simp only [genMultiDirHeight_def, hm_ne, ↓reduceIte]
        have hsum := Finset.single_le_sum (f := fun j' : Fin (m i) ↦ genDirHeight n d₀ (α i j'))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      exact h1.trans (h2.trans ((le_max_right d₀ _).trans (hsub i Q hQ).2.1))
    obtain ⟨b₁, hb₁Q⟩ := exists_mul_shift_mem_of_sideCard (hα i j) ha₀Q hcard_ij
    obtain ⟨b₂, hb₂M⟩ := (hM_ex i ⟨Q, hQ⟩).choose_spec.2.2 j _ hb₁Q
    refine ⟨b₁ + b₂, ?_⟩
    rw [show x + ((b₁ + b₂) * α i j) • stdBasisVec n i =
        (x + (b₁ * α i j) • stdBasisVec n i) + b₂ • (α i j • stdBasisVec n i) from
      funext fun k ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, hb₂M⟩⟩

/-- Side-length form of `Arxiv250200598.thm_strongZngen`: for all $n, d_0 \ge 1$ and nonzero step
integers $\alpha_{i,j}$, there exists $D_0 \ge 1$ such that every generalized $n$-dimensional
rectangle $R$ with `R.sideLen k ≥ D₀` in every direction $k$ contains a $d_0$-separated finite
marker set $M \subseteq R$ meeting every $(\alpha_{i,j} \mathbf{e}_i)$-line through $R$. -/
theorem thm_strongZngen_of_sideLen {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    (m : Fin n → ℕ) (α : (i : Fin n) → Fin (m i) → ℤ)
    (hα : ∀ (i : Fin n) (j : Fin (m i)), α i j ≠ 0) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ R : GenIntRect n, (∀ k : Fin n, D₀ ≤ R.sideLen k) →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d₀ ≤ intLInfDist x y) ∧
        (∀ (i : Fin n) (j : Fin (m i)), ∀ x ∈ R.toSet,
          ∃ a : ℤ, x + (a * α i j) • stdBasisVec n i ∈ M) := by
  obtain ⟨D₀, hD₀, hthm⟩ := thm_strongZngen hn hd₀ m α hα
  exact ⟨D₀, hD₀, fun R hR ↦ hthm R fun k ↦ by
    rw [GenIntRect.sideCard_eq_sideLen_add_one]; exact (hR k).trans (Nat.le_succ _)⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.thm_strongZngen`: for $n = 2$, $d_0 = 2$,
$m = ![2, 1]$, $\alpha_0 = ![2, 3]$, and $\alpha_1 = ![5]$ on the nondegenerate 2D square
$R = [0, D_0] \times [0, D_0]$, there exists a $2$-separated marker set $M \subseteq R$ with
$|M| \ge 2$ hitting every $(\alpha_{i,j} \mathbf{e}_i)$-line through $R$. -/
theorem exists_witness_thm_strongZngen :
    let m : Fin 2 → ℕ := ![2, 1]
    let α : (i : Fin 2) → Fin (m i) → ℤ :=
      fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2, 3] | 1, _ => ![5]
    ∃ (D₀ : ℕ) (R : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      1 ≤ D₀ ∧ R.IsNondegen ∧ (∀ k : Fin 2, R.sideLen k = D₀) ∧ 2 ≤ M.card ∧
      (M : Set (Fin 2 → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 2 ≤ intLInfDist x y) ∧
      (∀ (i : Fin 2) (j : Fin (m i)), ∀ x ∈ R.toSet,
        ∃ a : ℤ, x + (a * α i j) • stdBasisVec 2 i ∈ M) := by
  let m : Fin 2 → ℕ := ![2, 1]
  let α : (i : Fin 2) → Fin (m i) → ℤ :=
    fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => ![2, 3] | 1, _ => ![5]
  have hα : ∀ (i : Fin 2) (j : Fin (m i)), α i j ≠ 0 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ => exact show (2 : ℤ) ≠ 0 by omega
    | 0, _, 1, _ => exact show (3 : ℤ) ≠ 0 by omega
    | 1, _, 0, _ => exact show (5 : ℤ) ≠ 0 by omega
  obtain ⟨D₀, hD₀, hthm⟩ := thm_strongZngen (n := 2) (d₀ := 2) (by omega) (by omega) m α hα
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ (D₀ : ℤ), fun _ ↦ by omega⟩
  have hRnd : R.IsNondegen := fun _ ↦ by dsimp only [R]; omega
  have hRlen : ∀ k : Fin 2, R.sideLen k = D₀ := fun _ ↦ by
    rw [GenIntRect.sideLen_def]; dsimp only [R]; omega
  obtain ⟨M, hsub, hsep, hcov⟩ := hthm R fun k ↦ by
    rw [GenIntRect.sideCard_eq_sideLen_add_one, hRlen k]; omega
  let j₀ : Fin (m 0) := ⟨0, by decide⟩
  obtain ⟨a₀, ha₀⟩ := hcov 0 j₀ (0 : Fin 2 → ℤ) (fun _ ↦ by dsimp only [R, Pi.zero_apply]; omega)
  obtain ⟨a₁, ha₁⟩ := hcov 0 j₀ (stdBasisVec 2 1) (fun k ↦ by
    fin_cases k <;> simp [R, stdBasisVec_ne, stdBasisVec_self]; omega)
  have hpne : (0 : Fin 2 → ℤ) + (a₀ * α 0 j₀) • stdBasisVec 2 0 ≠
      stdBasisVec 2 1 + (a₁ * α 0 j₀) • stdBasisVec 2 0 := fun h ↦ by
    have := congr_fun h 1
    simp [stdBasisVec_ne (show (1 : Fin 2) ≠ 0 by decide), stdBasisVec_self] at this
  exact ⟨D₀, R, M, hD₀, hRnd, hRlen, Finset.one_lt_card.mpr ⟨_, ha₀, _, ha₁, hpne⟩,
    hsub, hsep, hcov⟩

end StrongZnGenTheorem

section DeltaCoreAndHittingLemma

/-- The $\delta$-core $C_\delta$ of a region map `reg`, consisting of all points $x$ whose
$\mathrm{reg}(x)$-boundary lies at $\ell_\infty$-distance strictly greater than $\delta$ from $0$
(equivalently, $\rho(x, [x] \setminus [x]_E) > \delta$). -/
def deltaCoreSet {n : ℕ} (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (δ : ℕ) :
    Set (addFreePart Bool (Fin n → ℤ)) :=
  {x | ∀ g : Fin n → ℤ, g ∉ (reg x).toSet → δ < intVecSupNorm g}

/-- Definitional unfolding of `Arxiv250200598.deltaCoreSet`. -/
lemma deltaCoreSet_def {n : ℕ} (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (δ : ℕ) :
    deltaCoreSet reg δ = {x | ∀ g : Fin n → ℤ, g ∉ (reg x).toSet → δ < intVecSupNorm g} := rfl

/-- Membership characterization for `Arxiv250200598.deltaCoreSet`. -/
@[simp, grind =] lemma mem_deltaCoreSet_iff {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {δ : ℕ}
    {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ deltaCoreSet reg δ ↔ ∀ g : Fin n → ℤ, g ∉ (reg x).toSet → δ < intVecSupNorm g := Iff.rfl

/-- Coordinatewise bound characterization of `Arxiv250200598.deltaCoreSet`: $x \in C_\delta$ iff
`(reg x).lower k + δ ≤ 0 ∧ δ ≤ (reg x).upper k` in every coordinate $k$. -/
theorem mem_deltaCoreSet_iff_bounds {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {δ : ℕ}
    {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ deltaCoreSet reg δ ↔
      ∀ k : Fin n, (reg x).lower k + (δ : ℤ) ≤ 0 ∧ (δ : ℤ) ≤ (reg x).upper k := by
  refine ⟨fun hx k ↦ ?_, fun hb g hg ↦ ?_⟩
  · have hmem : ∀ c : ℤ, c.natAbs ≤ δ → (c • stdBasisVec n k) ∈ (reg x).toSet := by
      intro c hc; by_contra hnot
      have hlt := hx _ hnot
      have hle : intVecSupNorm (c • stdBasisVec n k) ≤ δ := by
        rw [intVecSupNorm_le_iff]; intro j
        by_cases hjk : j = k
        · subst hjk; simpa [stdBasisVec_self] using hc
        · simp [stdBasisVec_ne hjk]
      omega
    have h1 := (hmem (-(δ : ℤ)) (by simp)) k; have h2 := (hmem (δ : ℤ) (by simp)) k
    simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at h1 h2; omega
  · rw [GenIntRect.mem_toSet, not_forall] at hg
    obtain ⟨k, hk⟩ := hg; have hbk := hb k
    exact lt_of_lt_of_le (by omega : δ < (g k).natAbs) (natAbs_le_intVecSupNorm g k)

/-- Orbit-distance characterization of `Arxiv250200598.deltaCoreSet`: $x \in C_\delta$ iff every
same-orbit point $y$ outside $x$'s `reg`-class has `orbitDist x y > δ`. -/
theorem mem_deltaCoreSet_iff_orbitDist {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {δ : ℕ}
    {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ deltaCoreSet reg δ ↔
      ∀ y : addFreePart Bool (Fin n → ℤ), SameOrbit x y →
        (∀ g ∈ (reg x).toSet, freeShift g x ≠ y) → (δ : ℕ∞) < orbitDist x y := by
  refine ⟨fun hx y hxy hnot ↦ ?_, fun horb g hg ↦ ?_⟩
  · rcases hxy with ⟨g, rfl⟩
    rw [orbitDist_freeShift_eq, Nat.cast_lt]; exact hx g fun hmem ↦ hnot g hmem rfl
  · have hlt := horb (freeShift g x) ⟨g, rfl⟩ fun g' hg' heq ↦
      hg ((freeShift_eq_iff_eq.mp heq) ▸ hg')
    rwa [orbitDist_freeShift_eq, Nat.cast_lt] at hlt

/-- For any locally constant region map `reg`, `Arxiv250200598.deltaCoreSet reg δ` is clopen. -/
theorem isClopen_deltaCoreSet {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg) (δ : ℕ) :
    IsClopen (deltaCoreSet reg δ) := by
  let S : Set (GenIntRect n) := {R | ∀ g : Fin n → ℤ, g ∉ R.toSet → δ < intVecSupNorm g}
  have heq : deltaCoreSet reg δ = reg ⁻¹' S := rfl
  rw [heq]; refine ⟨?_, hreg S⟩
  rw [← isOpen_compl_iff, ← Set.preimage_compl]; exact hreg Sᶜ

/-- Antitonicity of `Arxiv250200598.deltaCoreSet` in the radius $\delta$. -/
lemma deltaCoreSet_anti {n : ℕ} (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) : deltaCoreSet reg δ₂ ⊆ deltaCoreSet reg δ₁ :=
  fun _ hx g hg ↦ lt_of_le_of_lt h (hx g hg)

/-- The rectangular $\delta$-core of a generalized rectangle $R$ with all side cardinalities at
least $2 \delta + 1$, shrinking $[a_k, b_k]$ to $[a_k + \delta, b_k - \delta]$. -/
def deltaCoreRect {n : ℕ} (R : GenIntRect n) (δ : ℕ)
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ R.sideCard k) : GenIntRect n where
  lower := fun k ↦ R.lower k + (δ : ℤ)
  upper := fun k ↦ R.upper k - (δ : ℤ)
  le := fun k ↦ by have := R.natCast_sideCard k; have := h k; omega

/-- Lower endpoint of `Arxiv250200598.deltaCoreRect`. -/
@[simp, grind =] lemma deltaCoreRect_lower {n : ℕ} (R : GenIntRect n) (δ : ℕ)
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ R.sideCard k) (k : Fin n) :
    (deltaCoreRect R δ h).lower k = R.lower k + (δ : ℤ) := rfl

/-- Upper endpoint of `Arxiv250200598.deltaCoreRect`. -/
@[simp, grind =] lemma deltaCoreRect_upper {n : ℕ} (R : GenIntRect n) (δ : ℕ)
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ R.sideCard k) (k : Fin n) :
    (deltaCoreRect R δ h).upper k = R.upper k - (δ : ℤ) := rfl

/-- Taking the $\delta$-extension of `Arxiv250200598.deltaCoreRect R δ h` recovers $R$. -/
@[simp, grind =] lemma deltaExt_deltaCoreRect {n : ℕ} (R : GenIntRect n) (δ : ℕ)
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ R.sideCard k) :
    deltaExt (deltaCoreRect R δ h) δ = R := by ext k <;> simp

/-- Membership characterization for `Arxiv250200598.deltaCoreRect`. -/
lemma mem_deltaCoreRect_iff {n : ℕ} {R : GenIntRect n} {δ : ℕ}
    {h : ∀ k : Fin n, 2 * δ + 1 ≤ R.sideCard k} {g : Fin n → ℤ} :
    g ∈ (deltaCoreRect R δ h).toSet ↔
      ∀ k : Fin n, R.lower k + (δ : ℤ) ≤ g k ∧ g k ≤ R.upper k - (δ : ℤ) := Iff.rfl

/-- Characterization of `g ∈ (deltaCoreRect (reg x) δ h).toSet` as membership in `(reg x).toSet`
together with `freeShift g x ∈ deltaCoreSet reg δ`, for shift-equivariant `reg`. -/
lemma mem_deltaCoreRect_iff_mem_and_freeShift {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (x : addFreePart Bool (Fin n → ℤ)) (δ : ℕ)
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ (reg x).sideCard k) (g : Fin n → ℤ) :
    g ∈ (deltaCoreRect (reg x) δ h).toSet ↔
      g ∈ (reg x).toSet ∧ freeShift g x ∈ deltaCoreSet reg δ := by
  refine ⟨fun hg ↦ ?_, fun ⟨hgR, hcore⟩ ↦ ?_⟩
  · have hgR : g ∈ (reg x).toSet := fun k ↦ by have hgk := mem_deltaCoreRect_iff.mp hg k; omega
    refine ⟨hgR, mem_deltaCoreSet_iff_bounds.mpr fun k ↦ ?_⟩
    have hs := hshift x g hgR; have hgk := mem_deltaCoreRect_iff.mp hg k
    simp only [congr_fun hs.1 k, congr_fun hs.2 k, Pi.sub_apply]; omega
  · have hs := hshift x g hgR; have hb := mem_deltaCoreSet_iff_bounds.mp hcore
    refine mem_deltaCoreRect_iff.mpr fun k ↦ ?_
    have hbk := hb k; simp only [congr_fun hs.1 k, congr_fun hs.2 k, Pi.sub_apply] at hbk; omega

/-- Within `(reg x).toSet`, membership in `Arxiv250200598.deltaCoreRect (reg x) δ h` is equivalent
to `freeShift g x ∈ deltaCoreSet reg δ` for shift-equivariant `reg`. -/
lemma mem_deltaCoreRect_iff_freeShift {n : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {x : addFreePart Bool (Fin n → ℤ)} {δ : ℕ}
    (h : ∀ k : Fin n, 2 * δ + 1 ≤ (reg x).sideCard k)
    {g : Fin n → ℤ} (hg : g ∈ (reg x).toSet) :
    g ∈ (deltaCoreRect (reg x) δ h).toSet ↔ freeShift g x ∈ deltaCoreSet reg δ := by
  rw [mem_deltaCoreRect_iff_mem_and_freeShift hshift, and_iff_right hg]

private def orbitClassRect {n : ℕ} (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (x : addFreePart Bool (Fin n → ℤ)) (g : Fin n → ℤ) : GenIntRect n where
  lower := fun k ↦ g k + (reg (freeShift g x)).lower k
  upper := fun k ↦ g k + (reg (freeShift g x)).upper k
  le := fun k ↦ by have := (reg (freeShift g x)).le k; omega

private lemma self_mem_orbitClassRect {n : ℕ} {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ z, (0 : Fin n → ℤ) ∈ (reg z).toSet) (x : addFreePart Bool (Fin n → ℤ))
    (g : Fin n → ℤ) : g ∈ (orbitClassRect reg x g).toSet := fun k ↦ by
  have := hzero (freeShift g x) k; dsimp only [orbitClassRect, Pi.zero_apply] at this ⊢; omega

private lemma orbitClassRect_eq_of_mem {n : ℕ} {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hshift : ∀ z u, u ∈ (reg z).toSet →
      (reg (freeShift u z)).lower = (reg z).lower - u ∧
      (reg (freeShift u z)).upper = (reg z).upper - u)
    {x : addFreePart Bool (Fin n → ℤ)} {g₁ g₂ : Fin n → ℤ}
    (hg : g₂ ∈ (orbitClassRect reg x g₁).toSet) :
    orbitClassRect reg x g₂ = orbitClassRect reg x g₁ := by
  have hu : g₂ - g₁ ∈ (reg (freeShift g₁ x)).toSet := fun k ↦ by
    have := hg k; dsimp only [orbitClassRect, Pi.sub_apply] at this ⊢; omega
  have hs := hshift (freeShift g₁ x) (g₂ - g₁) hu
  rw [show freeShift (g₂ - g₁) (freeShift g₁ x) = freeShift g₂ x by
    rw [← freeShift_add, sub_add_cancel]] at hs
  ext k
  · have := congr_fun hs.1 k; dsimp only [orbitClassRect, Pi.sub_apply] at this ⊢; omega
  · have := congr_fun hs.2 k; dsimp only [orbitClassRect, Pi.sub_apply] at this ⊢; omega

/-- Slanted hitting lemma (`lem:hit`): if `reg` is a shift-equivariant region map on
$F(2^{\mathbb{Z}^n})$ whose rectangles contain $0$ and have side cardinalities at least $\Delta$
(with $\Delta$ even), and $v \in \mathbb{Z}^n$ has all coordinates nonzero with
$2^{n+1} (\delta + 1) \|v\|_\infty < \Delta$, then every $x \in F(2^{\mathbb{Z}^n})$ admits an
integer $a \in [-\Delta/2, \Delta/2]$ such that $a v \cdot x \in C_\delta$. -/
theorem lem_hit {n Δ δ : ℕ} (hn : 1 ≤ n) (hΔ_even : Even Δ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, Δ ≤ (reg x).sideCard k)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (v : Fin n → ℤ) (hv : ∀ i : Fin n, v i ≠ 0)
    (hΔ_gt : 2 ^ (n + 1) * (δ + 1) * intVecSupNorm v < Δ) :
    ∀ x : addFreePart Bool (Fin n → ℤ),
      ∃ a : ℤ, -((Δ / 2 : ℕ) : ℤ) ≤ a ∧ a ≤ ((Δ / 2 : ℕ) : ℤ) ∧
        freeShift (a • v) x ∈ deltaCoreSet reg δ := by
  classical
  intro x; obtain ⟨H, rfl⟩ := hΔ_even
  rw [show (H + H) / 2 = H by omega]
  let V : ℕ := intVecSupNorm v
  have hV_pos : 1 ≤ V :=
    (Nat.succ_le_of_lt (Int.natAbs_pos.mpr (hv ⟨0, hn⟩))).trans (natAbs_le_intVecSupNorm v ⟨0, hn⟩)
  let M : ℕ := 2 ^ n * (δ + 1)
  have hMV_lt : M * V < H := by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    change 2 ^ (n + 1) * (δ + 1) * V < H + H at hΔ_gt; rw [hpow] at hΔ_gt
    have : 2 * (M * V) = 2 * 2 ^ n * (δ + 1) * V := by dsimp only [M]; ring
    omega
  have hM_le_H : M ≤ H := (Nat.le_mul_of_pos_right M hV_pos).trans hMV_lt.le
  let T : GenIntRect n := ⟨fun _ ↦ -(H : ℤ), fun _ ↦ (H : ℤ), fun _ ↦ by omega⟩
  let cornerMask : GenIntRect n → (Fin n → Bool) :=
    fun R i ↦ decide (¬ (R.lower i ≤ -(H : ℤ)))
  have hcorner_mem : ∀ R : GenIntRect n, (∀ k, H + H ≤ R.sideCard k) →
      (∃ y ∈ T.toSet, y ∈ R.toSet) → T.corner (cornerMask R) ∈ R.toSet := by
    intro R hRside ⟨y, hyT, hyR⟩ i
    have hyTi := hyT i; have hyRi := hyR i; have hRi := R.natCast_sideCard i
    dsimp only [T, cornerMask, GenIntRect.corner_apply] at hyTi ⊢
    by_cases hle : R.lower i ≤ -(H : ℤ)
    · have hfl : decide (¬ R.lower i ≤ -(H : ℤ)) = false := decide_eq_false (not_not.mpr hle)
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hle, hyTi.1.trans hyRi.2⟩
    · have htr : decide (¬ R.lower i ≤ -(H : ℤ)) = true := decide_eq_true hle
      simp only [htr, ↓reduceIte]
      have hH2 : (H : ℤ) + (H : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hRside i
      omega
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hI_card : I.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  have hpig : (Finset.univ : Finset (Fin n → Bool)).card * (2 * δ + 1) < I.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hI_card]
    dsimp only [M]; ring_nf; omega
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun a : ℤ ↦ cornerMask (orbitClassRect reg x (a • v)))
    (fun _ _ ↦ Finset.mem_univ _) hpig
  let S : Finset ℤ := I.filter fun a ↦ cornerMask (orbitClassRect reg x (a • v)) = m₀
  have hS_card : 2 * δ + 1 < S.card := hm₀
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let aMin : ℤ := S.min' hS_ne; let aMax : ℤ := S.max' hS_ne
  have haMin_mem : aMin ∈ S := Finset.min'_mem S hS_ne
  have haMax_mem : aMax ∈ S := Finset.max'_mem S hS_ne
  have ha_diff : aMin + 2 * (δ : ℤ) + 1 ≤ aMax := by
    have hsub : S ⊆ Finset.Icc aMin aMax :=
      fun a ha ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
    have hle := (Finset.card_le_card hsub).trans_eq (Int.card_Icc aMin aMax)
    omega
  have ha_in_T : ∀ a ∈ I, a • v ∈ T.toSet := by
    intro a ha k
    have habs_a : |a| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ha)
    have habs_v : |v k| ≤ (V : ℤ) := by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (natAbs_le_intVecSupNorm v k)
    exact abs_le.mp ((abs_mul a (v k)).le.trans
      ((mul_le_mul habs_a habs_v (abs_nonneg _) (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hMV_lt.le)))
  set R := orbitClassRect reg x (aMin • v)
  have hR_side : ∀ k, H + H ≤ R.sideCard k := fun k ↦ by
    have := hside (freeShift (aMin • v) x) k
    rw [GenIntRect.sideCard_def] at this ⊢; dsimp only [R, orbitClassRect]; omega
  have hR_eq_max : orbitClassRect reg x (aMax • v) = R := by
    have hsideMax : ∀ k, H + H ≤ (orbitClassRect reg x (aMax • v)).sideCard k := fun k ↦ by
      have := hside (freeShift (aMax • v) x) k
      rw [GenIntRect.sideCard_def] at this ⊢; dsimp only [orbitClassRect]; omega
    have hcMin : T.corner m₀ ∈ R.toSet := by
      rw [← (Finset.mem_filter.mp haMin_mem).2]
      exact hcorner_mem R hR_side ⟨aMin • v, ha_in_T aMin (Finset.mem_filter.mp haMin_mem).1,
        self_mem_orbitClassRect hzero x (aMin • v)⟩
    have hcMax : T.corner m₀ ∈ (orbitClassRect reg x (aMax • v)).toSet := by
      rw [← (Finset.mem_filter.mp haMax_mem).2]
      exact hcorner_mem _ hsideMax ⟨aMax • v, ha_in_T aMax (Finset.mem_filter.mp haMax_mem).1,
        self_mem_orbitClassRect hzero x (aMax • v)⟩
    exact (orbitClassRect_eq_of_mem hshift hcMax).symm.trans (orbitClassRect_eq_of_mem hshift hcMin)
  have haMin_R : aMin • v ∈ R.toSet := self_mem_orbitClassRect hzero x (aMin • v)
  have haMax_R : aMax • v ∈ R.toSet := hR_eq_max ▸ self_mem_orbitClassRect hzero x (aMax • v)
  let a₀ : ℤ := aMin + (δ : ℤ)
  have haMin_I := Finset.mem_Icc.mp (Finset.mem_filter.mp haMin_mem).1
  have haMax_I := Finset.mem_Icc.mp (Finset.mem_filter.mp haMax_mem).1
  have ha₀_core : ∀ k : Fin n, R.lower k + (δ : ℤ) ≤ (a₀ • v) k ∧
      (a₀ • v) k ≤ R.upper k - (δ : ℤ) := by
    intro k
    have h1 := haMin_R k; have h2 := haMax_R k
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    have hstep1 : a₀ * v k = aMin * v k + (δ : ℤ) * v k := by dsimp only [a₀]; ring
    have hstep2 : (a₀ + (δ : ℤ)) * v k = a₀ * v k + (δ : ℤ) * v k := by ring
    rcases lt_or_gt_of_ne (hv k) with hvk | hvk
    · have hmul1 : aMax * v k ≤ (a₀ + (δ : ℤ)) * v k :=
        mul_le_mul_of_nonpos_right (by omega) (le_of_lt hvk)
      have hmul2 : (δ : ℤ) * v k ≤ -(δ : ℤ) := by nlinarith
      omega
    · have hmul1 : (a₀ + (δ : ℤ)) * v k ≤ aMax * v k :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hvk)
      have hmul2 : (δ : ℤ) ≤ (δ : ℤ) * v k := by nlinarith
      omega
  have ha₀_R : a₀ • v ∈ R.toSet := fun k ↦ by have := ha₀_core k; omega
  have hR_eq_a₀ : orbitClassRect reg x (a₀ • v) = R := orbitClassRect_eq_of_mem hshift ha₀_R
  refine ⟨a₀, by omega, by omega, mem_deltaCoreSet_iff_bounds.mpr fun k ↦ ?_⟩
  have hck := ha₀_core k; rw [← hR_eq_a₀] at hck; dsimp only [orbitClassRect] at hck; omega

/-- Concrete non-vacuity witness for `Arxiv250200598.lem_hit`: on $F(2^{\mathbb{Z}^2})$ with
$\Delta = 18$, $\delta = 1$, and $v = (1, 1)$, every $x$ admits $a \in [-9, 9]$ with
$a v \cdot x \in C_1$. -/
theorem exists_witness_lem_hit :
    ∃ reg : addFreePart Bool (Fin 2 → ℤ) → GenIntRect 2,
      IsLocallyConstant reg ∧ (∀ x, (0 : Fin 2 → ℤ) ∈ (reg x).toSet) ∧
      (∀ x k, 18 ≤ (reg x).sideCard k) ∧
      (∀ x g, g ∈ (reg x).toSet →
        (reg (freeShift g x)).lower = (reg x).lower - g ∧
        (reg (freeShift g x)).upper = (reg x).upper - g) ∧
      ∀ x : addFreePart Bool (Fin 2 → ℤ),
        ∃ a : ℤ, -9 ≤ a ∧ a ≤ 9 ∧
          freeShift (a • (fun _ : Fin 2 ↦ (1 : ℤ))) x ∈ deltaCoreSet reg 1 := by
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ :=
    exists_clopen_rect_region_map_bool_intVec 2 18 (by decide)
  have hside18 : ∀ x k, 18 ≤ (reg x).sideCard k := fun x k ↦ by
    rcases hside x k with h | h <;> omega
  let v : Fin 2 → ℤ := fun _ ↦ 1
  have hv : ∀ i : Fin 2, v i ≠ 0 := fun _ ↦ by simp [v]
  have hnorm : intVecSupNorm v = 1 :=
    le_antisymm ((intVecSupNorm_le_iff v 1).mpr fun _ ↦ by simp [v])
      (by simpa [v] using natAbs_le_intVecSupNorm v 0)
  have hhit := lem_hit (n := 2) (Δ := 18) (δ := 1) (by decide) (by decide)
    reg hzero hside18 hshift v hv (by rw [hnorm]; decide)
  exact ⟨reg, hlc, hzero, hside18, hshift, fun x ↦ by
    obtain ⟨a, ha1, ha2, ha3⟩ := hhit x; exact ⟨a, by omega, by omega, ha3⟩⟩

end DeltaCoreAndHittingLemma

section RegionRefinementAndUpperFace

/-- Block index `min ((-a).toNat / D₁) (q - 1)` selecting the $0$-containing block of $[a, b]$. -/
def refineIdx (D₁ q : ℕ) (a : ℤ) : ℕ := min ((-a).toNat / D₁) (q - 1)

/-- Lower endpoint of the $0$-containing block in the $q$-ary refinement of $[a, b]$. -/
def refineLower (D₁ q : ℕ) (a b : ℤ) : ℤ := min b (a + ((refineIdx D₁ q a * D₁ : ℕ) : ℤ))

/-- Upper endpoint of the $0$-containing block in the $q$-ary refinement of $[a, b]$. -/
def refineUpper (D₁ q : ℕ) (a b : ℤ) : ℤ :=
  if refineIdx D₁ q a + 1 < q then
    max (min b (a + ((refineIdx D₁ q a * D₁ : ℕ) : ℤ)))
      (min b (a + (((refineIdx D₁ q a + 1) * D₁ : ℕ) : ℤ) - 1))
  else b

/-- `Arxiv250200598.refineLower` is unconditionally bounded above by
`Arxiv250200598.refineUpper`. -/
lemma refineLower_le_refineUpper (D₁ q : ℕ) (a b : ℤ) :
    refineLower D₁ q a b ≤ refineUpper D₁ q a b := by
  dsimp only [refineLower, refineUpper]; split_ifs
  · exact le_max_left _ _
  · exact min_le_left _ _

private lemma q_sub_one_mul_add {q D₁ : ℕ} (hq : 1 ≤ q) : (q - 1) * D₁ + D₁ = q * D₁ := by
  cases q with | zero => omega | succ q' => simp [Nat.succ_mul]

private lemma refineLower_eq {D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q) {a b : ℤ}
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hcard : (b - a + 1).toNat = q * D₁ ∨ (b - a + 1).toNat = q * D₁ + 1) :
    refineLower D₁ q a b = a + ((refineIdx D₁ q a * D₁ : ℕ) : ℤ) := by
  have hmul : refineIdx D₁ q a * D₁ ≤ (q - 1) * D₁ :=
    Nat.mul_le_mul_right D₁ (min_le_right _ _)
  have hq1 := q_sub_one_mul_add (D₁ := D₁) hq
  dsimp only [refineLower]; exact min_eq_right (by omega)

private lemma refineUpper_eq_of_lt {D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q) {a b : ℤ}
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hcard : (b - a + 1).toNat = q * D₁ ∨ (b - a + 1).toNat = q * D₁ + 1)
    (hlt : refineIdx D₁ q a + 1 < q) :
    refineUpper D₁ q a b = a + (((refineIdx D₁ q a + 1) * D₁ : ℕ) : ℤ) - 1 := by
  have hmul : (refineIdx D₁ q a + 1) * D₁ ≤ (q - 1) * D₁ := Nat.mul_le_mul_right D₁ (by omega)
  have hq1 := q_sub_one_mul_add (D₁ := D₁) hq
  have hj1 : refineIdx D₁ q a * D₁ + D₁ = (refineIdx D₁ q a + 1) * D₁ := by ring
  dsimp only [refineUpper]; simp only [hlt, ↓reduceIte]
  rw [min_eq_right (by omega), min_eq_right (by omega)]; exact max_eq_right (by omega)

private lemma refineUpper_eq_of_not_lt {D₁ q : ℕ} {a b : ℤ}
    (hnlt : ¬ (refineIdx D₁ q a + 1 < q)) : refineUpper D₁ q a b = b := by
  dsimp only [refineUpper]; simp only [hnlt, ↓reduceIte]

/-- Deterministic $q$-ary refinement of a region map `reg`: splits each coordinate interval
$[a_k, b_k]$ of `reg x` (having cardinality $q D_1$ or $q D_1 + 1$) into $q$ subintervals of
cardinality $D_1$ (with the last subinterval absorbing an extra point when
$b_k - a_k + 1 = q D_1 + 1$), returning the subinterval containing $0$. -/
def refineRegionMap {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n)
    (x : addFreePart Bool (Fin n → ℤ)) : GenIntRect n where
  lower := fun k ↦ refineLower D₁ q ((reg x).lower k) ((reg x).upper k)
  upper := fun k ↦ refineUpper D₁ q ((reg x).lower k) ((reg x).upper k)
  le := fun k ↦ refineLower_le_refineUpper D₁ q ((reg x).lower k) ((reg x).upper k)

/-- Lower endpoint of `Arxiv250200598.refineRegionMap`. -/
@[simp, grind =] lemma refineRegionMap_lower {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (x : addFreePart Bool (Fin n → ℤ))
    (k : Fin n) :
    (refineRegionMap D₁ q reg x).lower k =
      refineLower D₁ q ((reg x).lower k) ((reg x).upper k) := rfl

/-- Upper endpoint of `Arxiv250200598.refineRegionMap`. -/
@[simp, grind =] lemma refineRegionMap_upper {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (x : addFreePart Bool (Fin n → ℤ))
    (k : Fin n) :
    (refineRegionMap D₁ q reg x).upper k =
      refineUpper D₁ q ((reg x).lower k) ((reg x).upper k) := rfl

/-- Every refined rectangle `refineRegionMap D₁ q reg x` is contained in `(reg x).toSet`. -/
theorem refineRegionMap_subset {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) (x : addFreePart Bool (Fin n → ℤ)) :
    (refineRegionMap D₁ q reg x).toSet ⊆ (reg x).toSet := by
  intro g hg k
  have hgk := hg k; simp only [refineRegionMap_lower, refineRegionMap_upper] at hgk
  have hlo : (reg x).lower k ≤ refineLower D₁ q ((reg x).lower k) ((reg x).upper k) := by
    dsimp only [refineLower]; exact le_min ((reg x).le k) (by omega)
  have hhi : refineUpper D₁ q ((reg x).lower k) ((reg x).upper k) ≤ (reg x).upper k := by
    dsimp only [refineUpper]; split_ifs
    · exact max_le (min_le_left _ _) (min_le_left _ _)
    · exact le_rfl
  exact ⟨hlo.trans hgk.1, hgk.2.trans hhi⟩

/-- If `reg` is locally constant, then `Arxiv250200598.refineRegionMap D₁ q reg` is locally
constant. -/
theorem isLocallyConstant_refineRegionMap {n : ℕ} (D₁ q : ℕ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg) :
    IsLocallyConstant (refineRegionMap D₁ q reg) :=
  hreg.comp (g := fun R : GenIntRect n ↦
    (⟨fun k ↦ refineLower D₁ q (R.lower k) (R.upper k),
      fun k ↦ refineUpper D₁ q (R.lower k) (R.upper k),
      fun k ↦ refineLower_le_refineUpper D₁ q (R.lower k) (R.upper k)⟩ : GenIntRect n))

/-- Every refined rectangle `refineRegionMap D₁ q reg x` contains $0 \in \mathbb{Z}^n$. -/
theorem zero_mem_refineRegionMap {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (x : addFreePart Bool (Fin n → ℤ)) :
    (0 : Fin n → ℤ) ∈ (refineRegionMap D₁ q reg x).toSet := by
  intro k
  have h0k := hzero x k; have hsk := hside x k
  rw [GenIntRect.sideCard_def] at hsk; dsimp only [Pi.zero_apply] at h0k ⊢
  simp only [refineRegionMap_lower, refineRegionMap_upper]
  have hlo := refineLower_eq hD₁ hq h0k.1 h0k.2 hsk
  let t : ℕ := (-(reg x).lower k).toNat
  have hj_mul_le : refineIdx D₁ q ((reg x).lower k) * D₁ ≤ t :=
    (Nat.mul_le_mul_right D₁ (min_le_left _ _)).trans (Nat.div_mul_le_self t D₁)
  refine ⟨by rw [hlo]; omega, ?_⟩
  by_cases hlt : refineIdx D₁ q ((reg x).lower k) + 1 < q
  · have hhi := refineUpper_eq_of_lt hD₁ hq h0k.1 h0k.2 hsk hlt
    have hj_eq : refineIdx D₁ q ((reg x).lower k) = t / D₁ := by
      dsimp only [refineIdx] at hlt ⊢; exact min_eq_left (by omega)
    have ht_lt : t < (refineIdx D₁ q ((reg x).lower k) + 1) * D₁ := by
      rw [hj_eq, Nat.mul_comm]; exact Nat.lt_mul_div_succ t (by omega)
    rw [hhi]; omega
  · rw [refineUpper_eq_of_not_lt hlt]; exact h0k.2

/-- Every coordinate side cardinality of `refineRegionMap D₁ q reg x` is $D_1$ or $D_1 + 1$. -/
theorem refineRegionMap_sideCard {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (x : addFreePart Bool (Fin n → ℤ)) (k : Fin n) :
    (refineRegionMap D₁ q reg x).sideCard k = D₁ ∨
      (refineRegionMap D₁ q reg x).sideCard k = D₁ + 1 := by
  have h0k := hzero x k; have hsk := hside x k
  rw [GenIntRect.sideCard_def] at hsk ⊢; dsimp only [Pi.zero_apply] at h0k
  simp only [refineRegionMap_lower, refineRegionMap_upper]
  have hlo := refineLower_eq hD₁ hq h0k.1 h0k.2 hsk
  by_cases hlt : refineIdx D₁ q ((reg x).lower k) + 1 < q
  · left; have hhi := refineUpper_eq_of_lt hD₁ hq h0k.1 h0k.2 hsk hlt
    have hj1 : refineIdx D₁ q ((reg x).lower k) * D₁ + D₁ =
        (refineIdx D₁ q ((reg x).lower k) + 1) * D₁ := by ring
    rw [hlo, hhi]; omega
  · have hj_eq : refineIdx D₁ q ((reg x).lower k) = q - 1 := by
      have : refineIdx D₁ q ((reg x).lower k) ≤ q - 1 := min_le_right _ _; omega
    have hq1 := q_sub_one_mul_add (D₁ := D₁) hq
    rw [hlo, refineUpper_eq_of_not_lt hlt, hj_eq]
    rcases hsk with hs1 | hs2 <;> [left; right] <;> omega

/-- Shift equivariance of `Arxiv250200598.refineRegionMap`: for any $g$ in the refined rectangle
of $x$, `refineRegionMap D₁ q reg (freeShift g x)` is the $(-g)$-translate of
`refineRegionMap D₁ q reg x`. -/
theorem refineRegionMap_shift {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (x : addFreePart Bool (Fin n → ℤ)) (g : Fin n → ℤ)
    (hg : g ∈ (refineRegionMap D₁ q reg x).toSet) :
    (refineRegionMap D₁ q reg (freeShift g x)).lower =
      (refineRegionMap D₁ q reg x).lower - g ∧
    (refineRegionMap D₁ q reg (freeShift g x)).upper =
      (refineRegionMap D₁ q reg x).upper - g := by
  have hs := hshift x g (refineRegionMap_subset D₁ q reg x hg)
  have hcoord : ∀ k : Fin n,
      (refineRegionMap D₁ q reg (freeShift g x)).lower k =
        (refineRegionMap D₁ q reg x).lower k - g k ∧
      (refineRegionMap D₁ q reg (freeShift g x)).upper k =
        (refineRegionMap D₁ q reg x).upper k - g k := by
    intro k
    have h0x := hzero x k; have h0y := hzero (freeShift g x) k
    have hsx := hside x k; have hsy := hside (freeShift g x) k
    rw [GenIntRect.sideCard_def] at hsx hsy; dsimp only [Pi.zero_apply] at h0x h0y
    have hgk := hg k; simp only [refineRegionMap_lower, refineRegionMap_upper] at hgk ⊢
    have hlo_x := refineLower_eq hD₁ hq h0x.1 h0x.2 hsx
    have hlo_y := refineLower_eq hD₁ hq h0y.1 h0y.2 hsy
    have hlow_eq : (reg (freeShift g x)).lower k = (reg x).lower k - g k := congr_fun hs.1 k
    have hup_eq : (reg (freeShift g x)).upper k = (reg x).upper k - g k := congr_fun hs.2 k
    let j : ℕ := refineIdx D₁ q ((reg x).lower k)
    let t' : ℕ := (-(reg (freeShift g x)).lower k).toNat
    have hj_eq : refineIdx D₁ q ((reg (freeShift g x)).lower k) = j := by
      by_cases hlt : j + 1 < q
      · have hhi_x := refineUpper_eq_of_lt hD₁ hq h0x.1 h0x.2 hsx hlt
        rw [hlo_x, hhi_x] at hgk
        have hj1 : (j + 1) * D₁ = j * D₁ + D₁ := by ring
        have ht'_bounds : j * D₁ ≤ t' ∧ t' < j * D₁ + D₁ := by
          dsimp only [j, t'] at hj1 ⊢; omega
        let r : ℕ := t' - j * D₁
        have ht'_split : t' = r + D₁ * j := by
          have : D₁ * j = j * D₁ := Nat.mul_comm D₁ j; omega
        have hdiv : t' / D₁ = j := by
          rw [ht'_split, Nat.add_mul_div_left r j (by omega),
            Nat.div_eq_of_lt (by omega : r < D₁), zero_add]
        dsimp only [refineIdx]; rw [show (-(reg (freeShift g x)).lower k).toNat = t' from rfl, hdiv]
        exact min_eq_left (by omega)
      · have hj_q : j = q - 1 := by have : j ≤ q - 1 := min_le_right _ _; omega
        rw [hlo_x, show refineIdx D₁ q ((reg x).lower k) = j from rfl, hj_q] at hgk
        have hdiv_ge : q - 1 ≤ t' / D₁ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        dsimp only [refineIdx]
        rw [show (-(reg (freeShift g x)).lower k).toNat = t' from rfl, min_eq_right hdiv_ge, hj_q]
    refine ⟨by rw [hlo_y, hlo_x, hj_eq, hlow_eq]; ring, ?_⟩
    by_cases hlt : refineIdx D₁ q ((reg x).lower k) + 1 < q
    · have hlt' : refineIdx D₁ q ((reg (freeShift g x)).lower k) + 1 < q := hj_eq ▸ hlt
      have hhi_x := refineUpper_eq_of_lt hD₁ hq h0x.1 h0x.2 hsx hlt
      have hhi_y := refineUpper_eq_of_lt hD₁ hq h0y.1 h0y.2 hsy hlt'
      rw [hhi_y, hhi_x, hj_eq, hlow_eq]; ring
    · have hnlt' : ¬ (refineIdx D₁ q ((reg (freeShift g x)).lower k) + 1 < q) := hj_eq ▸ hlt
      rw [refineUpper_eq_of_not_lt hlt, refineUpper_eq_of_not_lt hnlt', hup_eq]
  exact ⟨funext fun k ↦ (hcoord k).1, funext fun k ↦ (hcoord k).2⟩

/-- The upper-face union $X \subseteq F(2^{\mathbb{Z}^n})$: the union of all $F$-classes meeting
the upper face $F_i(R) = \{z \in R \mid \mathbf{e}_i \cdot z \notin R\}$ of their ambient
$E_\Delta$-class $R$ in at least one coordinate direction $i$. -/
def upperFaceUnion {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) :
    Set (addFreePart Bool (Fin n → ℤ)) :=
  {x | ∃ i : Fin n, (refineRegionMap D₁ q reg x).upper i = (reg x).upper i}

/-- Definitional unfolding of `Arxiv250200598.upperFaceUnion`. -/
lemma upperFaceUnion_def {n : ℕ} (D₁ q : ℕ)
    (reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n) :
    upperFaceUnion D₁ q reg =
      {x | ∃ i : Fin n, (refineRegionMap D₁ q reg x).upper i = (reg x).upper i} := rfl

/-- Membership characterization for `Arxiv250200598.upperFaceUnion`. -/
@[simp, grind =] lemma mem_upperFaceUnion_iff {n : ℕ} {D₁ q : ℕ}
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {x : addFreePart Bool (Fin n → ℤ)} :
    x ∈ upperFaceUnion D₁ q reg ↔
      ∃ i : Fin n, (refineRegionMap D₁ q reg x).upper i = (reg x).upper i := Iff.rfl

/-- For any locally constant region map `reg`, `Arxiv250200598.upperFaceUnion D₁ q reg` is
clopen. -/
theorem isClopen_upperFaceUnion {n : ℕ} (D₁ q : ℕ)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} (hreg : IsLocallyConstant reg) :
    IsClopen (upperFaceUnion D₁ q reg) := by
  let S : Set (GenIntRect n) :=
    {R | ∃ i : Fin n, refineUpper D₁ q (R.lower i) (R.upper i) = R.upper i}
  have heq : upperFaceUnion D₁ q reg = reg ⁻¹' S := rfl
  rw [heq]; refine ⟨?_, hreg S⟩
  rw [← isOpen_compl_iff, ← Set.preimage_compl]; exact hreg Sᶜ

/-- Saturation of `Arxiv250200598.upperFaceUnion` under $F$-classes: if $x \in X$ and $g$ belongs
to the refined rectangle of $x$, then $g \cdot x \in X$. -/
theorem upperFaceUnion_closed_under_refined {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {x : addFreePart Bool (Fin n → ℤ)} {g : Fin n → ℤ}
    (hx : x ∈ upperFaceUnion D₁ q reg) (hg : g ∈ (refineRegionMap D₁ q reg x).toSet) :
    freeShift g x ∈ upperFaceUnion D₁ q reg := by
  obtain ⟨i, hi⟩ := hx
  have href := refineRegionMap_shift hD₁ hq hzero hside hshift x g hg
  have hreg := hshift x g (refineRegionMap_subset D₁ q reg x hg)
  exact ⟨i, by rw [congr_fun href.2 i, congr_fun hreg.2 i, Pi.sub_apply, Pi.sub_apply, hi]⟩

private lemma upper_le_of_refineRegionMap_upper_eq {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {x : addFreePart Bool (Fin n → ℤ)}
    {i : Fin n} (h0x : (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hsx : (reg x).sideCard i = q * D₁ ∨ (reg x).sideCard i = q * D₁ + 1)
    (hi : (refineRegionMap D₁ q reg x).upper i = (reg x).upper i) :
    (reg x).upper i ≤ (D₁ : ℤ) := by
  have h0i := h0x i; rw [GenIntRect.sideCard_def] at hsx; dsimp only [Pi.zero_apply] at h0i
  rw [refineRegionMap_upper] at hi
  have hq1 := q_sub_one_mul_add (D₁ := D₁) hq
  have hnlt : ¬ (refineIdx D₁ q ((reg x).lower i) + 1 < q) := by
    intro hlt
    have hup := refineUpper_eq_of_lt hD₁ hq h0i.1 h0i.2 hsx hlt
    have hmul : (refineIdx D₁ q ((reg x).lower i) + 1) * D₁ ≤ (q - 1) * D₁ :=
      Nat.mul_le_mul_right D₁ (by omega)
    rw [hup] at hi; omega
  have hj_eq : refineIdx D₁ q ((reg x).lower i) = q - 1 := by
    have : refineIdx D₁ q ((reg x).lower i) ≤ q - 1 := min_le_right _ _; omega
  have hdiv : q - 1 ≤ (-(reg x).lower i).toNat / D₁ := by
    have : min ((-(reg x).lower i).toNat / D₁) (q - 1) = q - 1 := hj_eq; omega
  have hmul_le : (q - 1) * D₁ ≤ (-(reg x).lower i).toNat :=
    (Nat.le_div_iff_mul_le (by omega)).mp hdiv
  omega

/-- Orbit-distance separation between `Arxiv250200598.upperFaceUnion D₁ q reg` and
`Arxiv250200598.deltaCoreSet reg (2 * D₁)`: any same-orbit pair $x \in X$ and $y \in C_{2 D_1}$
with $d_0 + 1 \le D_1$ satisfies $\mathrm{orbitDist}(x, y) \ge d_0$. -/
theorem orbitDist_ge_of_upperFaceUnion_of_deltaCoreSet {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    {x y : addFreePart Bool (Fin n → ℤ)} {d₀ : ℕ}
    (hx : x ∈ upperFaceUnion D₁ q reg) (hy : y ∈ deltaCoreSet reg (2 * D₁))
    (hxy : SameOrbit x y) (hd₀ : d₀ + 1 ≤ D₁) :
    (d₀ : ℕ∞) ≤ orbitDist x y := by
  obtain ⟨i, hi⟩ := hx
  have hup := upper_le_of_refineRegionMap_upper_eq hD₁ hq (hzero x) (hside x i) hi
  obtain ⟨g, rfl⟩ := hxy; rw [orbitDist_freeShift_eq, Nat.cast_le]
  by_cases hg : g ∈ (reg x).toSet
  · have hs := hshift x g hg; have hyi := (mem_deltaCoreSet_iff_bounds.mp hy i).2
    rw [congr_fun hs.2 i, Pi.sub_apply] at hyi
    exact (by omega : d₀ ≤ D₁).trans
      ((by omega : D₁ ≤ (g i).natAbs).trans (natAbs_le_intVecSupNorm g i))
  · have hgt : 2 * D₁ < intVecSupNorm g := by
      by_contra hle
      have hng : intVecSupNorm (-g) ≤ 2 * D₁ := by rw [intVecSupNorm_neg]; omega
      have hng_mem : -g ∈ (reg (freeShift g x)).toSet := by
        by_contra hnot; exact absurd (hy (-g) hnot) (by omega)
      have hs := hshift (freeShift g x) (-g) hng_mem; rw [freeShift_neg_add] at hs
      refine hg fun k ↦ ?_
      have h0k := hzero (freeShift g x) k
      have hlk := congr_fun hs.1 k; have huk := congr_fun hs.2 k
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h0k hlk huk; omega
    omega

private lemma mem_upperFaceUnion_of_upper_eq_zero {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n} {y : addFreePart Bool (Fin n → ℤ)}
    {i : Fin n} (h0y : (0 : Fin n → ℤ) ∈ (reg y).toSet)
    (hsy : (reg y).sideCard i = q * D₁ ∨ (reg y).sideCard i = q * D₁ + 1)
    (hup0 : (reg y).upper i = 0) : y ∈ upperFaceUnion D₁ q reg := by
  have h0i := h0y i; rw [GenIntRect.sideCard_def] at hsy; dsimp only [Pi.zero_apply] at h0i
  have hq1 := q_sub_one_mul_add (D₁ := D₁) hq
  have hdiv : q - 1 ≤ (-(reg y).lower i).toNat / D₁ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hnlt : ¬ (refineIdx D₁ q ((reg y).lower i) + 1 < q) := by
    dsimp only [refineIdx]; rw [min_eq_right hdiv]; omega
  exact ⟨i, by rw [refineRegionMap_upper, refineUpper_eq_of_not_lt hnlt]⟩

private lemma smul_stdBasisVec_mem_of_zero_mem {n : ℕ} {R : GenIntRect n} {i : Fin n} {c : ℤ}
    (h0 : (0 : Fin n → ℤ) ∈ R.toSet) (hlo : R.lower i ≤ c) (hhi : c ≤ R.upper i) :
    c • stdBasisVec n i ∈ R.toSet := fun k ↦ by
  by_cases hki : k = i
  · subst hki; simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]; exact ⟨hlo, hhi⟩
  · simpa [stdBasisVec_ne hki] using h0 k

/-- Bounded axial hitting of `Arxiv250200598.upperFaceUnion D₁ q reg`: for every point $x$ and
coordinate direction $i$, there exist $a, b \le q D_1 + 1$ such that
$(a \mathbf{e}_i) \cdot x \in X$ and $(-b \mathbf{e}_i) \cdot x \in X$. -/
theorem exists_shift_mem_upperFaceUnion {n D₁ q : ℕ} (hD₁ : 1 ≤ D₁) (hq : 1 ≤ q)
    {reg : addFreePart Bool (Fin n → ℤ) → GenIntRect n}
    (hzero : ∀ x, (0 : Fin n → ℤ) ∈ (reg x).toSet)
    (hside : ∀ x k, (reg x).sideCard k = q * D₁ ∨ (reg x).sideCard k = q * D₁ + 1)
    (hshift : ∀ x g, g ∈ (reg x).toSet →
      (reg (freeShift g x)).lower = (reg x).lower - g ∧
      (reg (freeShift g x)).upper = (reg x).upper - g)
    (x : addFreePart Bool (Fin n → ℤ)) (i : Fin n) :
    ∃ a b : ℕ, a ≤ q * D₁ + 1 ∧ b ≤ q * D₁ + 1 ∧
      freeShift ((a : ℤ) • stdBasisVec n i) x ∈ upperFaceUnion D₁ q reg ∧
      freeShift ((-(b : ℤ)) • stdBasisVec n i) x ∈ upperFaceUnion D₁ q reg := by
  have h0x := hzero x i; have hsx := hside x i
  rw [GenIntRect.sideCard_def] at hsx; dsimp only [Pi.zero_apply] at h0x
  let a : ℕ := ((reg x).upper i).toNat
  have ha_mem := smul_stdBasisVec_mem_of_zero_mem (i := i) (c := (a : ℤ)) (hzero x)
    (by omega) (by omega)
  have ha_upper : (reg (freeShift ((a : ℤ) • stdBasisVec n i) x)).upper i = 0 := by
    have := congr_fun (hshift x _ ha_mem).2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at this; omega
  have ha_in_X := mem_upperFaceUnion_of_upper_eq_zero hD₁ hq (hzero _) (hside _ i) ha_upper
  let b₁ : ℕ := (-(reg x).lower i).toNat + 1
  let z := freeShift ((-(b₁ : ℤ)) • stdBasisVec n i) x
  have hz0 := hzero z i; dsimp only [Pi.zero_apply] at hz0
  have hz_lt : (reg z).upper i < (b₁ : ℤ) := by
    by_contra hge
    have hw_mem := smul_stdBasisVec_mem_of_zero_mem (i := i) (c := (b₁ : ℤ)) (hzero z)
      (by omega) (by omega)
    have hfz : freeShift ((b₁ : ℤ) • stdBasisVec n i) z = x := by
      dsimp only [z]; rw [← freeShift_add, ← add_smul, add_neg_cancel, zero_smul, freeShift_zero]
    have hlow := congr_fun (hshift z _ hw_mem).1 i; rw [hfz] at hlow
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at hlow; omega
  let u : ℕ := ((reg z).upper i).toNat
  let b : ℕ := b₁ - u
  have hu_mem := smul_stdBasisVec_mem_of_zero_mem (i := i) (c := (u : ℤ)) (hzero z)
    (by omega) (by omega)
  have hfb : freeShift ((-(b : ℤ)) • stdBasisVec n i) x =
      freeShift ((u : ℤ) • stdBasisVec n i) z := by
    dsimp only [z]; rw [← freeShift_add, ← add_smul]
    congr 1; ext k; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; omega
  have hb_upper : (reg (freeShift ((-(b : ℤ)) • stdBasisVec n i) x)).upper i = 0 := by
    rw [hfb]; have := congr_fun (hshift z _ hu_mem).2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one] at this; omega
  exact ⟨a, b, by omega, by omega, ha_in_X,
    mem_upperFaceUnion_of_upper_eq_zero hD₁ hq (hzero _) (hside _ i) hb_upper⟩

/-- Concrete non-vacuity witness for `Arxiv250200598.refineRegionMap` and
`Arxiv250200598.upperFaceUnion`: on $F(2^{\mathbb{Z}^2})$ with $D_1 = 3, q = 2$, $X$ is clopen,
nonempty, and co-nonempty. -/
theorem exists_witness_upperFaceUnion :
    ∃ reg : addFreePart Bool (Fin 2 → ℤ) → GenIntRect 2,
      IsLocallyConstant reg ∧ (∀ x, (0 : Fin 2 → ℤ) ∈ (reg x).toSet) ∧
      (∀ x k, (reg x).sideCard k = 2 * 3 ∨ (reg x).sideCard k = 2 * 3 + 1) ∧
      (∀ x g, g ∈ (reg x).toSet →
        (reg (freeShift g x)).lower = (reg x).lower - g ∧
        (reg (freeShift g x)).upper = (reg x).upper - g) ∧
      IsClopen (upperFaceUnion 3 2 reg) ∧
      (upperFaceUnion 3 2 reg).Nonempty ∧ (upperFaceUnion 3 2 reg)ᶜ.Nonempty := by
  obtain ⟨reg, hlc, hside, hzero, hshift, _, _, _⟩ :=
    exists_clopen_rect_region_map_bool_intVec 2 6 (by decide)
  have hside' : ∀ x k, (reg x).sideCard k = 2 * 3 ∨ (reg x).sideCard k = 2 * 3 + 1 :=
    fun x k ↦ by simpa using hside x k
  have := nontrivial_addFreePart_bool_intVec 2
  obtain ⟨x⟩ := (inferInstance : Nonempty (addFreePart Bool (Fin 2 → ℤ)))
  obtain ⟨a, _, _, _, haX, _⟩ :=
    exists_shift_mem_upperFaceUnion (n := 2) (D₁ := 3) (q := 2)
      (by decide) (by decide) hzero hside' hshift x 0
  let y := freeShift ((reg x).lower) x
  have hy_not : y ∉ upperFaceUnion 3 2 reg := by
    rintro ⟨i, hi⟩
    have hs := hshift x (reg x).lower (GenIntRect.lower_mem_toSet (reg x))
    have hlow : (reg y).lower i = 0 := by
      have := congr_fun hs.1 i; change (reg y).lower i = (reg x).lower i - (reg x).lower i at this
      omega
    have hup : (reg y).upper i = (reg x).upper i - (reg x).lower i := congr_fun hs.2 i
    have hsy := hside' y i; rw [GenIntRect.sideCard_def] at hsy
    have hidx0 : refineIdx 3 2 ((reg y).lower i) = 0 := by dsimp only [refineIdx]; rw [hlow]; decide
    have href := refineUpper_eq_of_lt (D₁ := 3) (q := 2) (by decide) (by decide)
      (by omega) (by omega) hsy (by rw [hidx0]; decide)
    rw [refineRegionMap_upper, href, hidx0, hlow] at hi; omega
  exact ⟨reg, hlc, hzero, hside', hshift, isClopen_upperFaceUnion 3 2 hlc, ⟨_, haX⟩, ⟨y, hy_not⟩⟩

end RegionRefinementAndUpperFace

end Papers.arxiv_2502_00598
