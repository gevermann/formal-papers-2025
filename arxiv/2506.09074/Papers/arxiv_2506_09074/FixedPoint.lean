module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Fixed Points of
   Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces",
   arXiv:2506.09074, https://arxiv.org/abs/2506.09074. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09074.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Fixed-Point Theorem for Non-Expansive Leader Contractions in $b$-Metric Spaces

This module formalizes the main fixed-point theorem and remarks of Section 2
of Hassan Khandani, *"Fixed Points of Meir-Keeler and Leader Contractions with bounded orbits in
b-Metric Spaces"* (`arXiv:2506.09074`), together with explicit counterexamples to secondary
claims in that section and standing-hypothesis witnesses.

## Main declarations

- `SigmaSeq`, `sigmaTerm`, `sigmaLevel`, `thetaLevel`: the asymptotic orbit-separation
  quantities $\Sigma$, $\sigma(m, n, p)$, $\sigma(p)$, and $\theta(p)$, together with
  nonnegativity, boundedness, antitonicity, and `tendsto_sigmaLevel_zero`.
- `tendsto_step_dist_zero`: convergence $\lim_{n \to \infty} d(T^n x, T^{n+1} x) = 0$ for any
  non-expansive Leader contraction with bounded orbits in a $b$-metric space.
- `IsNonexpansiveLeaderContraction.isFixedPt_of_convergesTo_iterate`,
  `IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt_of_isCauchySeq`,
  `IsNonexpansiveLeaderContraction.isCauchySeq_iterate_of_isBMetric_one`,
  `IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt`,
  `IsNonexpansiveLeaderContraction.exists_isFixedPt`,
  `IsNonexpansiveLeaderContraction.unique_isFixedPt`,
  `IsNonexpansiveLeaderContraction.fixedPoint`,
  `IsNonexpansiveLeaderContraction.isFixedPt_fixedPoint`: fixed-point identification and
  uniqueness in general $b$-metric spaces (`s ≥ 1`), and unconditional Picard convergence and
  fixed-point existence on complete metric spaces (`s = 1`) under standard Lean axioms.
- `IsNonexpansiveLeaderContraction.convergesTo_of_isFixedPt`,
  `IsNonexpansive.hasBoundedOrbits_of_isFixedPt`,
  `IsNonexpansive.hasBoundedOrbits_iff_exists_isBoundedSet`,
  `IsNonexpansiveLeaderContraction.exists_isFixedPt_iff_hasBoundedOrbits`,
  `IsNonexpansiveLeaderContraction.convergesTo_forall_or_fixedPt_free`: orbit convergence to
  any fixed point, equivalence between boundedness of one orbit and all orbits for non-expansive
  maps, fixed-point vs. bounded-orbit equivalence at `s = 1`, and the convergence-or-free
  dichotomy for non-expansive Leader contractions in general $b$-metric spaces (`s ≥ 1`).
- `not_exists_isFixedPt_of_isNonexpansive_hasBoundedOrbits`: counterexample showing that without
  the Leader contraction condition, a non-expansive map with bounded orbits on a complete
  metric space (`s = 1`) need not admit a fixed point.
- `sup_le_inf_counterexample`, `noTriangleSemimetricDist`, and `remark_no_triangle_counterexample`:
  explicit counterexamples to the $\sup \le \inf$ step in Theorem 2.2 and to Remark 2.4
  dropping the $b$-metric triangle inequality.
- `exists_nontrivial_complete_bMetric_fixedPt_s_one` and
  `exists_nontrivial_complete_bMetric_fixedPt_s_two`: nontrivial complete $b$-metric witnesses
  at `s = 1` and `s = 2` satisfying the contraction and bounded-orbit hypotheses.

## Source correspondence

- `Bounded_orbits.tex`, Section 2:
  - Theorem 2.2 (`\label{thm_leader}`, lines 214–321): `SigmaSeq`, `sigmaTerm`, `sigmaLevel`,
    `thetaLevel`, `tendsto_sigmaLevel_zero`, `tendsto_step_dist_zero`,
    `IsNonexpansiveLeaderContraction.isFixedPt_of_convergesTo_iterate`,
    `IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt_of_isCauchySeq`,
    `IsNonexpansiveLeaderContraction.isCauchySeq_iterate_of_isBMetric_one`,
    `IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt`,
    `IsNonexpansiveLeaderContraction.exists_isFixedPt`,
    `IsNonexpansiveLeaderContraction.unique_isFixedPt`.
  - Remark 2.3 (lines 322–324): `IsNonexpansiveLeaderContraction.convergesTo_of_isFixedPt`,
    `IsNonexpansive.hasBoundedOrbits_of_isFixedPt`,
    `IsNonexpansive.hasBoundedOrbits_iff_exists_isBoundedSet`,
    `IsNonexpansiveLeaderContraction.exists_isFixedPt_iff_hasBoundedOrbits`,
    `IsNonexpansiveLeaderContraction.convergesTo_forall_or_fixedPt_free`,
    `not_exists_isFixedPt_of_isNonexpansive_hasBoundedOrbits`.
  - Lines 288–297 and Remark 2.4 (lines 326–328): `sup_le_inf_counterexample`,
    `noTriangleSemimetricDist`, `remark_no_triangle_counterexample`.
-/

public section

namespace Papers.arxiv_2506_09074

open Filter Set
open scoped Topology

section AsymptoticLevels

variable {X : Type*}

/-- The index set $\Sigma$ of pairs of divergent sequences $(m, n)$ in $\mathbb{N}$ satisfying
$m(k) \le n(k)$ for all $k \in \mathbb{N}$. -/
@[expose] def SigmaSeq : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {mn | (∀ k : ℕ, mn.1 k ≤ mn.2 k) ∧
    Tendsto mn.1 atTop atTop ∧ Tendsto mn.2 atTop atTop}

/-- Explicit unfolding of `SigmaSeq`. -/
lemma sigmaSeq_def :
    SigmaSeq = {mn | (∀ k : ℕ, mn.1 k ≤ mn.2 k) ∧
      Tendsto mn.1 atTop atTop ∧ Tendsto mn.2 atTop atTop} := rfl

/-- Membership characterization for `SigmaSeq`. -/
@[simp, grind =]
lemma mem_sigmaSeq_iff {mn : (ℕ → ℕ) × (ℕ → ℕ)} :
    mn ∈ SigmaSeq ↔
      (∀ k : ℕ, mn.1 k ≤ mn.2 k) ∧ Tendsto mn.1 atTop atTop ∧ Tendsto mn.2 atTop atTop :=
  Iff.rfl

/-- The index set `SigmaSeq` is nonempty. -/
theorem nonempty_sigmaSeq : SigmaSeq.Nonempty :=
  ⟨(id, id), fun _ ↦ le_rfl, tendsto_id, tendsto_id⟩

private lemma tendsto_add_const_nat {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (r : ℕ) :
    Tendsto (fun k ↦ f k + r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    (tendsto_atTop_atTop.mp hf b).imp fun _ hN k hk ↦ le_trans (hN k hk) (Nat.le_add_right _ r)

/-- Shifting both sequences in a pair `(m, n) ∈ SigmaSeq` by a constant `r : ℕ` preserves
membership in `SigmaSeq`. -/
theorem add_const_mem_sigmaSeq {mn : (ℕ → ℕ) × (ℕ → ℕ)} (hmn : mn ∈ SigmaSeq) (r : ℕ) :
    (fun k ↦ mn.1 k + r, fun k ↦ mn.2 k + r) ∈ SigmaSeq :=
  ⟨fun k ↦ Nat.add_le_add_right (hmn.1 k) r,
    tendsto_add_const_nat hmn.2.1 r,
    tendsto_add_const_nat hmn.2.2 r⟩

/-- The infimum $\sigma(m, n, p) = \inf_{k \ge 0} d(T^{m(k)+p} x, T^{n(k)+p} x)$ along a pair
`mn = (m, n)` at shift `p`. -/
@[expose] noncomputable def sigmaTerm (d : X → X → ℝ) (T : X → X) (x : X)
    (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ d ((T^[mn.1 k + p]) x) ((T^[mn.2 k + p]) x))

/-- Explicit unfolding of `sigmaTerm`. -/
lemma sigmaTerm_def (d : X → X → ℝ) (T : X → X) (x : X)
    (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) :
    sigmaTerm d T x mn p =
      sInf (Set.range fun k : ℕ ↦ d ((T^[mn.1 k + p]) x) ((T^[mn.2 k + p]) x)) := rfl

/-- The infimum $\sigma(p) = \inf_{(m, n) \in \Sigma} \sigma(m, n, p)$ at shift `p`. -/
@[expose] noncomputable def sigmaLevel (d : X → X → ℝ) (T : X → X) (x : X) (p : ℕ) : ℝ :=
  sInf ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq)

/-- Explicit unfolding of `sigmaLevel`. -/
lemma sigmaLevel_def (d : X → X → ℝ) (T : X → X) (x : X) (p : ℕ) :
    sigmaLevel d T x p = sInf ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq) := rfl

/-- The supremum $\theta(p) = \sup_{(m, n) \in \Sigma} \sigma(m, n, p)$ at shift `p`. -/
@[expose] noncomputable def thetaLevel (d : X → X → ℝ) (T : X → X) (x : X) (p : ℕ) : ℝ :=
  sSup ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq)

/-- Explicit unfolding of `thetaLevel`. -/
lemma thetaLevel_def (d : X → X → ℝ) (T : X → X) (x : X) (p : ℕ) :
    thetaLevel d T x p = sSup ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq) := rfl

/-- Nonnegativity of `sigmaTerm` when `d` is nonnegative. -/
theorem sigmaTerm_nonneg {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) (T : X → X) (x : X)
    (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) :
    0 ≤ sigmaTerm d T x mn p := by
  rw [sigmaTerm_def]
  apply Real.sInf_nonneg
  rintro _ ⟨k, rfl⟩
  exact hd _ _

private lemma bddBelow_sigmaTerm_range {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) (T : X → X)
    (x : X) (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) :
    BddBelow (Set.range fun k : ℕ ↦ d ((T^[mn.1 k + p]) x) ((T^[mn.2 k + p]) x)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact hd _ _⟩

private lemma bddBelow_sigmaTerm_image {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) (T : X → X)
    (x : X) (p : ℕ) :
    BddBelow ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq) :=
  ⟨0, by rintro _ ⟨mn, _, rfl⟩; exact sigmaTerm_nonneg hd T x mn p⟩

/-- Upper bound on `sigmaTerm` by any orbit diameter bound `M`. -/
theorem sigmaTerm_le_of_orbit_bound {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    {x : X} {M : ℝ} (hM : ∀ u ∈ picardOrbit T x, ∀ v ∈ picardOrbit T x, d u v ≤ M)
    (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) :
    sigmaTerm d T x mn p ≤ M := by
  rw [sigmaTerm_def]
  calc
    sInf (Set.range fun k : ℕ ↦ d ((T^[mn.1 k + p]) x) ((T^[mn.2 k + p]) x)) ≤
        d ((T^[mn.1 0 + p]) x) ((T^[mn.2 0 + p]) x) :=
      csInf_le (bddBelow_sigmaTerm_range hd T x mn p) ⟨0, rfl⟩
    _ ≤ M :=
      hM _ (iterate_mem_picardOrbit T x _) _ (iterate_mem_picardOrbit T x _)

/-- Boundedness from above of `{σ(m, n, p) | (m, n) ∈ Σ}` under `HasBoundedOrbits d T`. -/
theorem bddAbove_sigmaTerm_image {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hbdd : HasBoundedOrbits d T) (x : X) (p : ℕ) :
    BddAbove ((fun mn ↦ sigmaTerm d T x mn p) '' SigmaSeq) := by
  obtain ⟨M, _, hM⟩ := hbdd x
  refine ⟨M, ?_⟩
  rintro _ ⟨mn, _, rfl⟩
  exact sigmaTerm_le_of_orbit_bound hd hM mn p

/-- Nonnegativity of `sigmaLevel` when `d` is nonnegative. -/
theorem sigmaLevel_nonneg {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) (T : X → X) (x : X)
    (p : ℕ) :
    0 ≤ sigmaLevel d T x p := by
  rw [sigmaLevel_def]
  apply Real.sInf_nonneg
  rintro _ ⟨mn, _, rfl⟩
  exact sigmaTerm_nonneg hd T x mn p

/-- Nonnegativity of `thetaLevel` when `d` is nonnegative and orbits are bounded. -/
theorem thetaLevel_nonneg {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hbdd : HasBoundedOrbits d T) (x : X) (p : ℕ) :
    0 ≤ thetaLevel d T x p := by
  obtain ⟨mn, hmn⟩ := nonempty_sigmaSeq
  rw [thetaLevel_def]
  exact (sigmaTerm_nonneg hd T x mn p).trans
    (le_csSup (bddAbove_sigmaTerm_image hd hbdd x p) ⟨mn, hmn, rfl⟩)

/-- At each shift `p`, `sigmaLevel d T x p ≤ thetaLevel d T x p` when orbits are bounded. -/
theorem sigmaLevel_le_thetaLevel {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hbdd : HasBoundedOrbits d T) (x : X) (p : ℕ) :
    sigmaLevel d T x p ≤ thetaLevel d T x p := by
  obtain ⟨mn, hmn⟩ := nonempty_sigmaSeq
  have hmem : sigmaTerm d T x mn p ∈ (fun mn' ↦ sigmaTerm d T x mn' p) '' SigmaSeq :=
    ⟨mn, hmn, rfl⟩
  rw [sigmaLevel_def, thetaLevel_def]
  exact (csInf_le (bddBelow_sigmaTerm_image hd T x p) hmem).trans
    (le_csSup (bddAbove_sigmaTerm_image hd hbdd x p) hmem)

/-- Uniform upper bound on `thetaLevel d T x p` across all `p : ℕ` under `HasBoundedOrbits`. -/
theorem thetaLevel_le_of_bounded {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hbdd : HasBoundedOrbits d T) (x : X) :
    ∃ M ≥ 0, ∀ p : ℕ, thetaLevel d T x p ≤ M := by
  obtain ⟨M, hM₀, hM⟩ := hbdd x
  refine ⟨M, hM₀, fun p ↦ ?_⟩
  rw [thetaLevel_def]
  apply csSup_le (nonempty_sigmaSeq.image _)
  rintro _ ⟨mn, _, rfl⟩
  exact sigmaTerm_le_of_orbit_bound hd hM mn p

/-- Monotonicity $\sigma(m, n, p + 1) \le \sigma(m, n, p)$ for non-expansive $T$. -/
theorem sigmaTerm_succ_le {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hT : IsNonexpansive d T) (x : X) (mn : (ℕ → ℕ) × (ℕ → ℕ)) (p : ℕ) :
    sigmaTerm d T x mn (p + 1) ≤ sigmaTerm d T x mn p := by
  rw [sigmaTerm_def, sigmaTerm_def]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨k, rfl⟩
  have hstep :
      d ((T^[mn.1 k + (p + 1)]) x) ((T^[mn.2 k + (p + 1)]) x) ≤
        d ((T^[mn.1 k + p]) x) ((T^[mn.2 k + p]) x) := by
    rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact hT _ _
  exact (csInf_le (bddBelow_sigmaTerm_range hd T x mn (p + 1)) ⟨k, rfl⟩).trans hstep

/-- Antitonicity of `p ↦ sigmaLevel d T x p` for non-expansive $T$. -/
theorem antitone_sigmaLevel {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hT : IsNonexpansive d T) (x : X) :
    Antitone (sigmaLevel d T x) := by
  refine antitone_nat_of_succ_le fun p ↦ ?_
  rw [sigmaLevel_def, sigmaLevel_def]
  apply le_csInf (nonempty_sigmaSeq.image _)
  rintro _ ⟨mn, hmn, rfl⟩
  exact (csInf_le (bddBelow_sigmaTerm_image hd T x (p + 1)) ⟨mn, hmn, rfl⟩).trans
    (sigmaTerm_succ_le hd hT x mn p)

/-- Antitonicity of `p ↦ thetaLevel d T x p` for non-expansive $T$ with bounded orbits. -/
theorem antitone_thetaLevel {d : X → X → ℝ} (hd : ∀ u v : X, 0 ≤ d u v) {T : X → X}
    (hbdd : HasBoundedOrbits d T) (hT : IsNonexpansive d T) (x : X) :
    Antitone (thetaLevel d T x) := by
  refine antitone_nat_of_succ_le fun p ↦ ?_
  rw [thetaLevel_def, thetaLevel_def]
  apply csSup_le (nonempty_sigmaSeq.image _)
  rintro _ ⟨mn, hmn, rfl⟩
  exact (sigmaTerm_succ_le hd hT x mn p).trans
    (le_csSup (bddAbove_sigmaTerm_image hd hbdd x p) ⟨mn, hmn, rfl⟩)

/-- Convergence $\lim_{p \to \infty} \sigma(p) = 0$ for any non-expansive Leader contraction
on a $b$-metric space. -/
theorem tendsto_sigmaLevel_zero {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {T : X → X} (hT : IsNonexpansiveLeaderContraction d T) (x : X) :
    Tendsto (sigmaLevel d T x) atTop (nhds 0) := by
  have hanti : Antitone (sigmaLevel d T x) := antitone_sigmaLevel hd.nonneg hT.1 x
  have hbdd : BddBelow (Set.range (sigmaLevel d T x)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact sigmaLevel_nonneg hd.nonneg T x p⟩
  have htend : Tendsto (sigmaLevel d T x) atTop (nhds (⨅ p, sigmaLevel d T x p)) :=
    tendsto_atTop_ciInf hanti hbdd
  set σInf : ℝ := ⨅ p, sigmaLevel d T x p
  have hσ_nonneg : 0 ≤ σInf := le_ciInf fun p ↦ sigmaLevel_nonneg hd.nonneg T x p
  suffices hσ_eq : σInf = 0 by simpa [hσ_eq] using htend
  by_contra hne
  have hσ_pos : 0 < σInf := lt_of_le_of_ne hσ_nonneg (Ne.symm hne)
  obtain ⟨δ, hδ, r, _, hr⟩ := hT.2 σInf hσ_pos
  have hev : ∀ᶠ p in atTop, sigmaLevel d T x p < σInf + δ :=
    htend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨p, hp⟩ := hev.exists
  rw [sigmaLevel_def] at hp
  obtain ⟨_, ⟨mn, hmn, rfl⟩, hmn_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_sigmaSeq.image _) hp
  dsimp only at hmn_lt
  rw [sigmaTerm_def] at hmn_lt
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hmn_lt
  have hlead := hr _ _ hk₀
  have hshift₁ : (T^[r]) ((T^[mn.1 k₀ + p]) x) = (T^[(mn.1 k₀ + r) + p]) x := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  have hshift₂ : (T^[r]) ((T^[mn.2 k₀ + p]) x) = (T^[(mn.2 k₀ + r) + p]) x := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [hshift₁, hshift₂] at hlead
  let mn' : (ℕ → ℕ) × (ℕ → ℕ) := (fun k ↦ mn.1 k + r, fun k ↦ mn.2 k + r)
  have hmn' : mn' ∈ SigmaSeq := add_const_mem_sigmaSeq hmn r
  have hterm_lt : sigmaTerm d T x mn' p < σInf := by
    rw [sigmaTerm_def]
    exact (csInf_le (bddBelow_sigmaTerm_range hd.nonneg T x mn' p) ⟨k₀, rfl⟩).trans_lt hlead
  have hlevel_lt : sigmaLevel d T x p < σInf := by
    rw [sigmaLevel_def]
    exact (csInf_le (bddBelow_sigmaTerm_image hd.nonneg T x p) ⟨mn', hmn', rfl⟩).trans_lt hterm_lt
  exact not_lt_of_ge (ciInf_le hbdd p) hlevel_lt

end AsymptoticLevels

section FixedPointTheorem

variable {X : Type*}

/-- Step-distance convergence $\lim_{n \to \infty} d(T^n x, T^{n+1} x) = 0$ for any
non-expansive Leader contraction in a $b$-metric space. -/
theorem tendsto_step_dist_zero {s : ℝ} {d : X → X → ℝ} (hd : BMetric.IsBMetric s d)
    {T : X → X} (hT : IsNonexpansiveLeaderContraction d T) (x : X) :
    Tendsto (fun n ↦ d ((T^[n]) x) ((T^[n + 1]) x)) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun n ↦ d ((T^[n]) x) ((T^[n + 1]) x)
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    calc
      a (n + 1) = d (T ((T^[n]) x)) (T ((T^[n + 1]) x)) := by
        dsimp [a]
        simp only [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      _ ≤ a n := hT.1 _ _
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd.nonneg _ _⟩
  have htend : Tendsto a atTop (nhds (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ n, a n
  have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ hd.nonneg _ _
  suffices hL_eq : L = 0 by simpa [a, hL_eq] using htend
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
  obtain ⟨δ, hδ, r, _, hr⟩ := hT.2 L hL_pos
  have hev : ∀ᶠ n in atTop, a n < L + δ := htend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  have hlead := hr _ _ hN
  have hshift₁ : (T^[r]) ((T^[N]) x) = (T^[N + r]) x := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hshift₂ : (T^[r]) ((T^[N + 1]) x) = (T^[(N + r) + 1]) x := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [hshift₁, hshift₂] at hlead
  exact not_lt_of_ge (ciInf_le hbdd (N + r)) hlead

/-- The Picard iterate sequence $(T^n x)_{n \ge 0}$ of a non-expansive Leader contraction is
a Cauchy sequence in any metric space (`s = 1`). -/
theorem IsNonexpansiveLeaderContraction.isCauchySeq_iterate_of_isBMetric_one
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d)
    (hT : IsNonexpansiveLeaderContraction d T) (x : X) :
    BMetric.IsCauchySeq d (fun n ↦ (T^[n]) x) := by
  rw [BMetric.isCauchySeq_iff]
  intro ε hε
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hT.2 ε hε
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let η : ℝ := δ / (2 * ((r : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_step_dist_zero hd hT x) η hη_pos
  have hstep_lt : ∀ n ≥ N₀, d ((T^[n]) x) ((T^[n + 1]) x) < η := by
    intro n hn
    have h1 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h1
    exact h1
  have hblock : ∀ k : ℕ, ∀ p ≥ N₀, d ((T^[p]) x) ((T^[p + k]) x) ≤ (k : ℝ) * η := by
    intro k
    induction k with
    | zero => intro p _; simp [hd.self]
    | succ k ih =>
      intro p hp
      have htri := hd.triangle ((T^[p]) x) ((T^[p + (k + 1)]) x) ((T^[p + k]) x)
      have h1 : d ((T^[p]) x) ((T^[p + k]) x) ≤ (k : ℝ) * η := ih p hp
      have h2 : d ((T^[p + k]) x) ((T^[p + k + 1]) x) ≤ η := (hstep_lt (p + k) (by omega)).le
      have h3 : 1 * ((k : ℝ) * η + η) ≤ ((k + 1 : ℕ) : ℝ) * η := by
        push_cast
        ring_nf
        exact le_rfl
      exact htri.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le_one).trans h3)
  have hshort : ∀ k ≤ r, ∀ p ≥ N₀, d ((T^[p]) x) ((T^[p + k]) x) < δ / 2 := by
    intro k hk p hp
    have h1 := hblock k p hp
    have h2 : (k : ℝ) * η < ((r : ℝ) + 1) * η := by
      have hk_lt : (k : ℝ) < (r : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
      exact mul_lt_mul_of_pos_right hk_lt hη_pos
    have h3 : ((r : ℝ) + 1) * η = δ / 2 := by
      dsimp [η]
      field_simp [hr_pos.ne']
    exact h1.trans_lt (h2.trans_eq h3)
  have hlong : ∀ k : ℕ, ∀ p ≥ N₀, d ((T^[p]) x) ((T^[p + k]) x) < ε + δ / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp
      by_cases hk : k ≤ r
      · have h1 := hshort k hk p hp
        linarith
      · push Not at hk
        have hm_lt : k - r < k := Nat.sub_lt (by omega) (by omega)
        have hih := ih (k - r) hm_lt p hp
        have hlead := hr ((T^[p]) x) ((T^[p + (k - r)]) x) (by linarith)
        have hsh₁ : (T^[r]) ((T^[p]) x) = (T^[p + r]) x := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        have hsh₂ : (T^[r]) ((T^[p + (k - r)]) x) = (T^[p + k]) x := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        rw [hsh₁, hsh₂] at hlead
        have hhead := hshort r le_rfl p hp
        have htri := hd.triangle ((T^[p]) x) ((T^[p + k]) x) ((T^[p + r]) x)
        linarith
  refine ⟨N₀ + r, fun m hm n hn ↦ ?_⟩
  have hle_case : ∀ a b : ℕ, N₀ + r ≤ a → a ≤ b → d ((T^[a]) x) ((T^[b]) x) < ε := by
    intro a b ha hab
    have hra : r + (a - r) = a := Nat.add_sub_of_le (le_trans (Nat.le_add_left r N₀) ha)
    have hpk := hlong (b - a) (a - r) (by omega)
    have hlead := hr ((T^[a - r]) x) ((T^[a - r + (b - a)]) x) (by linarith)
    have ha_eq : (T^[a]) x = (T^[r]) ((T^[a - r]) x) := by
      rw [← Function.iterate_add_apply, hra]
    have hb_eq : (T^[b]) x = (T^[r]) ((T^[a - r + (b - a)]) x) := by
      rw [← Function.iterate_add_apply, ← Nat.add_assoc, hra, Nat.add_sub_of_le hab]
    rw [ha_eq, hb_eq]
    exact hlead
  rcases le_total m n with hmn | hnm
  · exact hle_case m n hm hmn
  · rw [hd.symm]
    exact hle_case n m hn hnm

/-- In any $b$-metric space (`s ≥ 1`), the limit of a convergent Picard orbit of a non-expansive
Leader contraction is a fixed point of $T$ (without requiring continuity of $d$). -/
theorem IsNonexpansiveLeaderContraction.isFixedPt_of_convergesTo_iterate
    {s : ℝ} {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric s d)
    (hT : IsNonexpansiveLeaderContraction d T) {x z : X}
    (hz : BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) z) :
    Function.IsFixedPt T z := by
  rw [Function.IsFixedPt, ← hd.eq_zero_iff]
  refine le_antisymm ?_ (hd.nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε2s : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  obtain ⟨N, hN⟩ := hd.convergesTo_iff_eps.mp hz (ε / (2 * s)) hε2s
  have h1 : d ((T^[N]) x) z < ε / (2 * s) := hN N le_rfl
  have h2 : d ((T^[N + 1]) x) z < ε / (2 * s) := hN (N + 1) (Nat.le_succ N)
  have h3 : d (T z) ((T^[N + 1]) x) ≤ d ((T^[N]) x) z := by
    rw [Function.iterate_succ_apply']
    exact (hT.1 z ((T^[N]) x)).trans_eq (hd.symm z ((T^[N]) x))
  have htri := hd.triangle (T z) z ((T^[N + 1]) x)
  have hmul : s * (ε / (2 * s) + ε / (2 * s)) = ε := by
    have hsne : s ≠ 0 := hd.pos.ne'
    field_simp [hsne]
    ring
  have hle : s * (d (T z) ((T^[N + 1]) x) + d ((T^[N + 1]) x) z) ≤
      s * (ε / (2 * s) + ε / (2 * s)) :=
    mul_le_mul_of_nonneg_left (add_le_add (h3.trans h1.le) h2.le) hd.s_nonneg
  linarith

/-- In any complete $b$-metric space (`s ≥ 1`), every Cauchy Picard orbit of a non-expansive
Leader contraction converges to a fixed point of $T$. -/
theorem IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt_of_isCauchySeq
    {s : ℝ} {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) {x : X}
    (hcauchy : BMetric.IsCauchySeq d (fun n ↦ (T^[n]) x)) :
    ∃ z : X, Function.IsFixedPt T z ∧ BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) z := by
  obtain ⟨z, hz⟩ := hc _ hcauchy
  exact ⟨z, hT.isFixedPt_of_convergesTo_iterate hd hz, hz⟩

/-- In a complete metric space (`s = 1`), every Picard orbit of a non-expansive Leader
contraction converges to a fixed point of $T$. -/
theorem IsNonexpansiveLeaderContraction.tendsto_iterate_fixedPt
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) (x : X) :
    ∃ z : X, Function.IsFixedPt T z ∧ BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) z :=
  hT.tendsto_iterate_fixedPt_of_isCauchySeq hd hc
    (hT.isCauchySeq_iterate_of_isBMetric_one hd x)

/-- Existence of a fixed point for any non-expansive Leader contraction on a nonempty complete
metric space (`s = 1`). -/
theorem IsNonexpansiveLeaderContraction.exists_isFixedPt [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    ∃ z : X, Function.IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz, _⟩ := hT.tendsto_iterate_fixedPt hd hc x₀
  exact ⟨z, hz⟩

/-- Uniqueness of fixed points for any non-expansive Leader contraction on a $b$-metric space
(`s ≥ 1`). -/
theorem IsNonexpansiveLeaderContraction.unique_isFixedPt {s : ℝ} {d : X → X → ℝ}
    {T : X → X} (hd : BMetric.IsBMetric s d) (hT : IsNonexpansiveLeaderContraction d T)
    {p q : X} (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) :
    p = q := by
  by_contra hpq
  have hpos : 0 < d p q := hd.pos_of_ne hpq
  obtain ⟨δ, hδ, r, _, hr⟩ := hT.2 (d p q) hpos
  have hlead := hr p q (by linarith)
  rw [hp.iterate r, hq.iterate r] at hlead
  exact lt_irrefl _ hlead

/-- Existence and uniqueness of the fixed point of a non-expansive Leader contraction on a
nonempty complete metric space (`s = 1`). -/
theorem IsNonexpansiveLeaderContraction.existsUnique_isFixedPt [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    ∃! z : X, Function.IsFixedPt T z := by
  obtain ⟨z, hz⟩ := hT.exists_isFixedPt hd hc
  exact ⟨z, hz, fun y hy ↦ hT.unique_isFixedPt hd hy hz⟩

/-- The unique fixed point of a non-expansive Leader contraction on a nonempty complete metric
space (`s = 1`). -/
@[expose] noncomputable def IsNonexpansiveLeaderContraction.fixedPoint [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) : X :=
  (hT.exists_isFixedPt hd hc).choose

/-- Explicit unfolding of `IsNonexpansiveLeaderContraction.fixedPoint`. -/
lemma IsNonexpansiveLeaderContraction.fixedPoint_def [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    hT.fixedPoint hd hc = (hT.exists_isFixedPt hd hc).choose := rfl

/-- `IsNonexpansiveLeaderContraction.fixedPoint` is indeed a fixed point of $T$. -/
theorem IsNonexpansiveLeaderContraction.isFixedPt_fixedPoint [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    Function.IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.exists_isFixedPt hd hc).choose_spec

/-- Every fixed point of $T$ equals `IsNonexpansiveLeaderContraction.fixedPoint`. -/
theorem IsNonexpansiveLeaderContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) {q : X}
    (hq : Function.IsFixedPt T q) :
    q = hT.fixedPoint hd hc :=
  hT.unique_isFixedPt hd hq (hT.isFixedPt_fixedPoint hd hc)

/-- Every Picard orbit $(T^n x)_{n \ge 0}$ converges to
`IsNonexpansiveLeaderContraction.fixedPoint`. -/
theorem IsNonexpansiveLeaderContraction.convergesTo_fixedPoint [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) (x : X) :
    BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) (hT.fixedPoint hd hc) := by
  obtain ⟨z, hz, hconv⟩ := hT.tendsto_iterate_fixedPt hd hc x
  rwa [hT.eq_fixedPoint_of_isFixedPt hd hc hz] at hconv

end FixedPointTheorem

section OrbitBoundednessEquivalence

variable {X : Type*}

/-- In any $b$-metric space (`s ≥ 1`), if a non-expansive Leader contraction $T$ has a fixed point
$z$, then every Picard orbit $(T^n x)_{n \ge 0}$ converges to $z$. -/
theorem IsNonexpansiveLeaderContraction.convergesTo_of_isFixedPt {s : ℝ} {d : X → X → ℝ}
    {T : X → X} (hd : BMetric.IsBMetric s d) (hT : IsNonexpansiveLeaderContraction d T)
    {z : X} (hz : Function.IsFixedPt T z) (x : X) :
    BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) z := by
  let a : ℕ → ℝ := fun n ↦ d ((T^[n]) x) z
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    calc
      a (n + 1) = d (T ((T^[n]) x)) (T z) := by
        dsimp [a]
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hz.eq]
      _ ≤ a n := hT.1 _ _
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd.nonneg _ _⟩
  have htend : Tendsto a atTop (nhds (⨅ n, a n)) := tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ n, a n
  have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ hd.nonneg _ _
  suffices hL_eq : L = 0 by simpa [BMetric.convergesTo_iff, a, hL_eq] using htend
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
  obtain ⟨δ, hδ, r, _, hr⟩ := hT.2 L hL_pos
  have hev : ∀ᶠ n in atTop, a n < L + δ := htend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  have hlead := hr ((T^[N]) x) z hN
  have hshift : (T^[r]) ((T^[N]) x) = (T^[N + r]) x := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  rw [hshift, hz.iterate r] at hlead
  exact not_lt_of_ge (ciInf_le hbdd (N + r)) hlead

/-- If a non-expansive mapping $T$ on a $b$-metric space (`s ≥ 1`) has a fixed point, then all
of its Picard orbits are bounded. -/
theorem IsNonexpansive.hasBoundedOrbits_of_isFixedPt {s : ℝ} {d : X → X → ℝ} {T : X → X}
    (hd : BMetric.IsBMetric s d) (hT : IsNonexpansive d T) {z : X}
    (hz : Function.IsFixedPt T z) :
    HasBoundedOrbits d T := by
  intro x
  refine ⟨2 * s * d x z, by positivity [hd.s_nonneg, hd.nonneg x z], ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  have hm : d ((T^[m]) x) z ≤ d x z := by
    simpa only [(hz.iterate m).eq] using (hT.iterate m) x z
  have hn : d z ((T^[n]) x) ≤ d x z := by
    rw [hd.symm]
    simpa only [(hz.iterate n).eq] using (hT.iterate n) x z
  calc
    d ((T^[m]) x) ((T^[n]) x) ≤ s * (d ((T^[m]) x) z + d z ((T^[n]) x)) :=
      hd.triangle _ _ _
    _ ≤ s * (d x z + d x z) := mul_le_mul_of_nonneg_left (add_le_add hm hn) hd.s_nonneg
    _ = 2 * s * d x z := by ring

/-- For a non-expansive mapping $T$ on a nonempty $b$-metric space (`s ≥ 1`), all Picard orbits
are bounded if and only if at least one Picard orbit is bounded. -/
theorem IsNonexpansive.hasBoundedOrbits_iff_exists_isBoundedSet [Nonempty X] {s : ℝ}
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric s d) (hT : IsNonexpansive d T) :
    HasBoundedOrbits d T ↔ ∃ x : X, BMetric.IsBoundedSet d (picardOrbit T x) := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨x₀, h x₀⟩
  · rintro ⟨x₀, M₀, hM₀_nonneg, hM₀⟩ x
    refine ⟨s * (d x x₀ + s * (M₀ + d x x₀)),
      by positivity [hd.s_nonneg, hd.nonneg x x₀, hM₀_nonneg], ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm : d ((T^[m]) x) ((T^[m]) x₀) ≤ d x x₀ := (hT.iterate m) x x₀
    have hn : d ((T^[n]) x₀) ((T^[n]) x) ≤ d x x₀ := by
      rw [hd.symm]
      exact (hT.iterate n) x x₀
    have hmn : d ((T^[m]) x₀) ((T^[n]) x₀) ≤ M₀ :=
      hM₀ _ (iterate_mem_picardOrbit T x₀ m) _ (iterate_mem_picardOrbit T x₀ n)
    calc
      d ((T^[m]) x) ((T^[n]) x) ≤
          s * (d ((T^[m]) x) ((T^[m]) x₀) + d ((T^[m]) x₀) ((T^[n]) x)) :=
        hd.triangle _ _ _
      _ ≤ s * (d x x₀ + s * (d ((T^[m]) x₀) ((T^[n]) x₀) + d ((T^[n]) x₀) ((T^[n]) x))) := by
        gcongr
        · exact hd.s_nonneg
        · exact hd.triangle _ _ _
      _ ≤ s * (d x x₀ + s * (M₀ + d x x₀)) := by
        gcongr
        all_goals exact hd.s_nonneg

/-- On a nonempty complete metric space, a non-expansive Leader contraction has a fixed
point if and only if it has bounded orbits. -/
theorem IsNonexpansiveLeaderContraction.exists_isFixedPt_iff_hasBoundedOrbits [Nonempty X]
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    (∃ z : X, Function.IsFixedPt T z) ↔ HasBoundedOrbits d T :=
  ⟨by rintro ⟨z, hz⟩; exact hT.1.hasBoundedOrbits_of_isFixedPt hd hz,
    fun _ ↦ hT.exists_isFixedPt hd hc⟩

/-- In any $b$-metric space (`s ≥ 1`), for a non-expansive Leader contraction $T$, either
there exists a fixed point $z$ to which every Picard orbit converges, or $T$ has no fixed
point. -/
theorem IsNonexpansiveLeaderContraction.convergesTo_forall_or_fixedPt_free {s : ℝ}
    {d : X → X → ℝ} {T : X → X} (hd : BMetric.IsBMetric s d)
    (hT : IsNonexpansiveLeaderContraction d T) :
    (∃ z : X, Function.IsFixedPt T z ∧ ∀ x : X, BMetric.ConvergesTo d (fun n ↦ (T^[n]) x) z) ∨
      ¬ ∃ z : X, Function.IsFixedPt T z := by
  by_cases hex : ∃ z : X, Function.IsFixedPt T z
  · obtain ⟨z, hz⟩ := hex
    exact Or.inl ⟨z, hz, fun x ↦ hT.convergesTo_of_isFixedPt hd hz x⟩
  · exact Or.inr hex

end OrbitBoundednessEquivalence

section ErrataCounterexamples

/-- Counterexample showing that $\forall u,\, f(u) \le g(u)$ does not imply
$\sup_u f(u) \le \inf_u g(u)$ (even on `Fin 2` with `f = g`). -/
theorem sup_le_inf_counterexample :
    ∃ f g : Fin 2 → ℝ,
      (∀ u : Fin 2, f u ≤ g u) ∧ ¬ (sSup (Set.range f) ≤ sInf (Set.range g)) := by
  let f : Fin 2 → ℝ := fun u ↦ (u : ℝ)
  refine ⟨f, f, fun _ ↦ le_rfl, ?_⟩
  have hsup : (1 : ℝ) ≤ sSup (Set.range f) := by
    have h1 : f 1 = 1 := by simp [f]
    rw [← h1]
    exact le_csSup (Set.finite_range f).bddAbove ⟨1, rfl⟩
  have hinf : sInf (Set.range f) ≤ 0 := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact csInf_le (Set.finite_range f).bddBelow ⟨0, rfl⟩
  linarith

/-- Counterexample showing that without the Leader contraction condition, a non-expansive
self-map with bounded orbits on a nonempty, nontrivial complete metric space (`s = 1`) need not
have a fixed point (refuting `(2) → (1)` and `(3) → (1)` of Remark 2.3 for general
non-expansive maps). -/
theorem not_exists_isFixedPt_of_isNonexpansive_hasBoundedOrbits :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧ BMetric.IsBMetric 1 d ∧ BMetric.IsComplete d ∧
        IsNonexpansive d T ∧ HasBoundedOrbits d T ∧ ¬ ∃ z : X, Function.IsFixedPt T z := by
  refine ⟨Bool, BMetric.discreteDist, Bool.not, ⟨true⟩, inferInstance,
    BMetric.isBMetric_one_discreteDist Bool, BMetric.isComplete_discreteDist Bool, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp [BMetric.discreteDist_self, BMetric.discreteDist_of_ne]
  · intro x
    refine ⟨1, zero_le_one, fun u _ v _ ↦ ?_⟩
    by_cases huv : u = v
    · simp [huv, BMetric.discreteDist_self]
    · simp [BMetric.discreteDist_of_ne huv]
  · rintro ⟨z, hz⟩
    cases z <;> cases hz

/-- Symmetric semimetric on $\mathbb{N}$ defined by $d(a, b) = 0$ for $a = b$ and
$d(a, b) = \frac{2^{\max(a,b) - 2\min(a,b)}}{2^{\max(a,b) - 2\min(a,b)} + 1}$ for $a \ne b$.
With $T(n) = n + 1$, it satisfies nonnegativity, definiteness, symmetry, completeness,
uniqueness of limits, non-expansiveness, bounded orbits, and the Leader contraction condition,
yet fails the $b$-metric triangle inequality for every $s \in \mathbb{R}$ and has no fixed
point. -/
@[expose] noncomputable def noTriangleSemimetricDist (a b : ℕ) : ℝ :=
  if a = b then 0
  else (2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) /
    ((2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) + 1)

/-- Explicit unfolding of `noTriangleSemimetricDist`. -/
lemma noTriangleSemimetricDist_def (a b : ℕ) :
    noTriangleSemimetricDist a b =
      if a = b then 0
      else (2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) /
        ((2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) + 1) := rfl

/-- Pointwise evaluation of `noTriangleSemimetricDist`. -/
@[simp, grind =]
lemma noTriangleSemimetricDist_apply (a b : ℕ) :
    noTriangleSemimetricDist a b =
      if a = b then 0
      else (2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) /
        ((2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ))) + 1) := rfl

/-- Self-distance vanishes for `noTriangleSemimetricDist`. -/
lemma noTriangleSemimetricDist_self (a : ℕ) : noTriangleSemimetricDist a a = 0 := by
  simp

private noncomputable def semimetricExp (a b : ℕ) : ℝ :=
  (2 : ℝ) ^ (((max a b : ℤ) - 2 * (min a b : ℤ)))

private lemma semimetricExp_pos (a b : ℕ) : 0 < semimetricExp a b :=
  zpow_pos (by norm_num) _

private lemma noTriangleSemimetricDist_of_ne {a b : ℕ} (hab : a ≠ b) :
    noTriangleSemimetricDist a b = semimetricExp a b / (semimetricExp a b + 1) := by
  simp [hab, semimetricExp]

/-- Nonnegativity of `noTriangleSemimetricDist`. -/
theorem noTriangleSemimetricDist_nonneg (a b : ℕ) : 0 ≤ noTriangleSemimetricDist a b := by
  by_cases hab : a = b
  · simp [hab]
  · rw [noTriangleSemimetricDist_of_ne hab]
    have hq := semimetricExp_pos a b
    positivity

/-- Strict upper bound `noTriangleSemimetricDist a b < 1`. -/
theorem noTriangleSemimetricDist_lt_one (a b : ℕ) : noTriangleSemimetricDist a b < 1 := by
  by_cases hab : a = b
  · simp [hab]
  · rw [noTriangleSemimetricDist_of_ne hab]
    have hq := semimetricExp_pos a b
    rw [div_lt_one (by linarith)]
    linarith

/-- Definiteness of `noTriangleSemimetricDist`. -/
theorem noTriangleSemimetricDist_eq_zero_iff {a b : ℕ} :
    noTriangleSemimetricDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    rw [noTriangleSemimetricDist_of_ne hab] at h
    have hq := semimetricExp_pos a b
    have hpos : 0 < semimetricExp a b / (semimetricExp a b + 1) := by positivity
    linarith
  · rintro rfl
    exact noTriangleSemimetricDist_self a

/-- Symmetry of `noTriangleSemimetricDist`. -/
theorem noTriangleSemimetricDist_symm (a b : ℕ) :
    noTriangleSemimetricDist a b = noTriangleSemimetricDist b a := by
  by_cases hab : a = b
  · simp [hab]
  · have hba : b ≠ a := Ne.symm hab
    rw [noTriangleSemimetricDist_of_ne hab, noTriangleSemimetricDist_of_ne hba]
    simp [semimetricExp, max_comm, min_comm]

private lemma semimetricExp_succ_succ (a b : ℕ) :
    semimetricExp (a + 1) (b + 1) = semimetricExp a b / 2 := by
  dsimp [semimetricExp]
  have hexp : ((max (a + 1) (b + 1) : ℤ) - 2 * (min (a + 1) (b + 1) : ℤ)) =
      ((max a b : ℤ) - 2 * (min a b : ℤ)) - 1 := by
    omega
  rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

/-- The successor map `(· + 1)` is non-expansive for `noTriangleSemimetricDist`. -/
theorem isNonexpansive_noTriangleSemimetricDist :
    IsNonexpansive noTriangleSemimetricDist (· + 1) := by
  intro a b
  by_cases hab : a = b
  · simp [hab]
  · have hab' : a + 1 ≠ b + 1 := by omega
    rw [noTriangleSemimetricDist_of_ne hab', noTriangleSemimetricDist_of_ne hab,
      semimetricExp_succ_succ]
    have hq := semimetricExp_pos a b
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- All Picard orbits of `(· + 1)` are bounded for `noTriangleSemimetricDist`. -/
theorem hasBoundedOrbits_noTriangleSemimetricDist :
    HasBoundedOrbits noTriangleSemimetricDist (· + 1) := by
  intro x
  refine ⟨1, zero_le_one, ?_⟩
  intro u _ v _
  exact (noTriangleSemimetricDist_lt_one u v).le

/-- The successor map `(· + 1)` is a Leader contraction for `noTriangleSemimetricDist`. -/
theorem isLeaderContraction_noTriangleSemimetricDist :
    IsLeaderContraction noTriangleSemimetricDist (· + 1) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, 1, le_rfl, fun a b _ ↦ ?_⟩
    exact (noTriangleSemimetricDist_lt_one _ _).trans_le hε1
  · push Not at hε1
    refine ⟨(1 - ε) / 2, by linarith, ?_⟩
    set C : ℝ := (1 + ε) / (1 - ε)
    have hC_pos : 0 < C := by positivity
    obtain ⟨r₀, hr₀⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε hC_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    let r : ℕ := r₀ + 1
    have hr : (1 / 2 : ℝ) ^ r < ε / C := by
      calc
        (1 / 2 : ℝ) ^ r = (1 / 2 : ℝ) ^ r₀ * (1 / 2 : ℝ) := by simp [r, pow_succ]
        _ ≤ (1 / 2 : ℝ) ^ r₀ * 1 := by gcongr; norm_num
        _ = (1 / 2 : ℝ) ^ r₀ := mul_one _
        _ < ε / C := hr₀
    refine ⟨r, Nat.le_add_left 1 r₀, fun a b hab ↦ ?_⟩
    by_cases hab_eq : a = b
    · have heq : ((fun n ↦ n + 1)^[r]) a = ((fun n ↦ n + 1)^[r]) b := by rw [hab_eq]
      rw [heq, noTriangleSemimetricDist_self]
      exact hε
    · have hiter : ∀ k n : ℕ, ((fun m ↦ m + 1)^[k]) n = n + k := by
        intro k
        induction k with
        | zero => intro n; simp
        | succ k ih => intro n; simp [Function.iterate_succ_apply', ih, Nat.add_assoc]
      rw [hiter, hiter]
      have habr : a + r ≠ b + r := by omega
      rw [noTriangleSemimetricDist_of_ne hab_eq] at hab
      rw [noTriangleSemimetricDist_of_ne habr]
      have hq := semimetricExp_pos a b
      have hq_le : semimetricExp a b ≤ C := by
        have h1 : semimetricExp a b / (semimetricExp a b + 1) < (1 + ε) / 2 := by linarith
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at h1
        dsimp [C]
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have hqr_all : ∀ m : ℕ,
          semimetricExp (a + m) (b + m) = (1 / 2 : ℝ) ^ m * semimetricExp a b := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, ← Nat.add_assoc, semimetricExp_succ_succ, ih, pow_succ']
          ring
      have hqr_lt : semimetricExp (a + r) (b + r) < ε := by
        rw [hqr_all r]
        calc
          (1 / 2 : ℝ) ^ r * semimetricExp a b ≤ (1 / 2 : ℝ) ^ r * C :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
          _ < (ε / C) * C := mul_lt_mul_of_pos_right hr hC_pos
          _ = ε := div_mul_cancel₀ ε hC_pos.ne'
      have hqr_pos := semimetricExp_pos (a + r) (b + r)
      exact (div_le_self hqr_pos.le (by linarith)).trans_lt hqr_lt

/-- Convergence in `noTriangleSemimetricDist` characterizes eventually constant sequences. -/
theorem convergesTo_noTriangleSemimetricDist_iff {u : ℕ → ℕ} {l : ℕ} :
    BMetric.ConvergesTo noTriangleSemimetricDist u l ↔ ∀ᶠ n in atTop, u n = l := by
  constructor
  · intro hu
    rw [BMetric.convergesTo_iff, Metric.tendsto_atTop] at hu
    set eMin : ℤ := min (1 - (l : ℤ)) (2 - (l : ℤ))
    set qMin : ℝ := (2 : ℝ) ^ eMin
    have hqMin_pos : 0 < qMin := zpow_pos (by norm_num) _
    set ε : ℝ := qMin / (qMin + 1)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := hu ε hε_pos
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    by_contra hne
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (noTriangleSemimetricDist_nonneg _ _),
      noTriangleSemimetricDist_of_ne hne] at h1
    have hexp : eMin ≤ (max (u n) l : ℤ) - 2 * (min (u n) l : ℤ) := by
      dsimp [eMin]
      omega
    have hq_ge : qMin ≤ semimetricExp (u n) l :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    have hq := semimetricExp_pos (u n) l
    have hge : ε ≤ semimetricExp (u n) l / (semimetricExp (u n) l + 1) := by
      dsimp [ε]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · intro hev
    rw [BMetric.convergesTo_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [hn]

/-- Limits are unique in `noTriangleSemimetricDist`. -/
theorem convergesTo_noTriangleSemimetricDist_unique {u : ℕ → ℕ} {l₁ l₂ : ℕ}
    (hl₁ : BMetric.ConvergesTo noTriangleSemimetricDist u l₁)
    (hl₂ : BMetric.ConvergesTo noTriangleSemimetricDist u l₂) :
    l₁ = l₂ := by
  have hev₁ := convergesTo_noTriangleSemimetricDist_iff.mp hl₁
  have hev₂ := convergesTo_noTriangleSemimetricDist_iff.mp hl₂
  obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
  exact hn₁.symm.trans hn₂

/-- Completeness of `noTriangleSemimetricDist`. -/
theorem isComplete_noTriangleSemimetricDist : BMetric.IsComplete noTriangleSemimetricDist := by
  intro u hu
  rw [BMetric.isCauchySeq_iff] at hu
  obtain ⟨N₀, hN₀⟩ := hu (1 / 4) (by norm_num)
  have hbound : ∀ n ≥ N₀, u n ≤ 2 * u N₀ + 1 := by
    intro n hn
    by_cases heq : u N₀ = u n
    · omega
    · have h1 := hN₀ N₀ le_rfl n hn
      rw [noTriangleSemimetricDist_of_ne heq] at h1
      have hq := semimetricExp_pos (u N₀) (u n)
      have hq_lt : semimetricExp (u N₀) (u n) < 1 := by
        rw [div_lt_iff₀ (by linarith)] at h1
        linarith
      have hexp_lt : ((max (u N₀) (u n) : ℤ) - 2 * (min (u N₀) (u n) : ℤ)) < 0 := by
        by_contra hge
        push Not at hge
        have : (1 : ℝ) ≤ semimetricExp (u N₀) (u n) := by
          simpa [semimetricExp] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
        linarith
      omega
  set M : ℕ := 2 * u N₀ + 1
  set q₀ : ℝ := (2 : ℝ) ^ (-2 * (M : ℤ))
  have hq₀_pos : 0 < q₀ := zpow_pos (by norm_num) _
  set δ : ℝ := q₀ / (q₀ + 1)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := hu δ hδ_pos
  set N : ℕ := max N₀ N₁
  refine ⟨u N, convergesTo_noTriangleSemimetricDist_iff.mpr ?_⟩
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  by_contra hne
  have h1 := hN₁ N (le_max_right N₀ N₁) n (le_trans (le_max_right N₀ N₁) hn)
  rw [noTriangleSemimetricDist_of_ne (Ne.symm hne)] at h1
  have huN_le : u N ≤ M := hbound N (le_max_left N₀ N₁)
  have hun_le : u n ≤ M := hbound n (le_trans (le_max_left N₀ N₁) hn)
  have hexp : -2 * (M : ℤ) ≤ (max (u N) (u n) : ℤ) - 2 * (min (u N) (u n) : ℤ) := by omega
  have hq_ge : q₀ ≤ semimetricExp (u N) (u n) := zpow_le_zpow_right₀ (by norm_num) hexp
  have hq := semimetricExp_pos (u N) (u n)
  have hge : δ ≤ semimetricExp (u N) (u n) / (semimetricExp (u N) (u n) + 1) := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

/-- `noTriangleSemimetricDist` fails the $b$-metric triangle inequality for every
$s \in \mathbb{R}$. -/
theorem not_isBMetric_noTriangleSemimetricDist (s : ℝ) :
    ¬ BMetric.IsBMetric s noTriangleSemimetricDist := by
  intro hd
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * s)
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk
    linarith [hd.pos]
  have htri := hd.triangle (2 * k) (5 * k) (3 * k)
  have hne₁ : 2 * k ≠ 5 * k := by omega
  have hne₂ : 2 * k ≠ 3 * k := by omega
  have hne₃ : 3 * k ≠ 5 * k := by omega
  rw [noTriangleSemimetricDist_of_ne hne₁, noTriangleSemimetricDist_of_ne hne₂,
    noTriangleSemimetricDist_of_ne hne₃] at htri
  have hexp₁ : ((max (2 * k) (5 * k) : ℤ) - 2 * (min (2 * k) (5 * k) : ℤ)) = (k : ℤ) := by
    omega
  have hexp₂ : ((max (2 * k) (3 * k) : ℤ) - 2 * (min (2 * k) (3 * k) : ℤ)) = -(k : ℤ) := by
    omega
  have hexp₃ : ((max (3 * k) (5 * k) : ℤ) - 2 * (min (3 * k) (5 * k) : ℤ)) = -(k : ℤ) := by
    omega
  have hq₁ : semimetricExp (2 * k) (5 * k) = (2 : ℝ) ^ k := by
    simp [semimetricExp, hexp₁]
  have hq₂ : semimetricExp (2 * k) (3 * k) = ((2 : ℝ) ^ k)⁻¹ := by
    simp [semimetricExp, hexp₂, zpow_neg]
  have hq₃ : semimetricExp (3 * k) (5 * k) = ((2 : ℝ) ^ k)⁻¹ := by
    simp [semimetricExp, hexp₃, zpow_neg]
  rw [hq₁, hq₂, hq₃] at htri
  have h2k_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlhs : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hinv_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hterm_le : ((2 : ℝ) ^ k)⁻¹ / (((2 : ℝ) ^ k)⁻¹ + 1) ≤ ((2 : ℝ) ^ k)⁻¹ :=
    div_le_self hinv_nonneg (by linarith)
  have hrhs : s * (((2 : ℝ) ^ k)⁻¹ / (((2 : ℝ) ^ k)⁻¹ + 1) +
      ((2 : ℝ) ^ k)⁻¹ / (((2 : ℝ) ^ k)⁻¹ + 1)) ≤ 2 * s * ((2 : ℝ) ^ k)⁻¹ := by
    calc
      s * (((2 : ℝ) ^ k)⁻¹ / (((2 : ℝ) ^ k)⁻¹ + 1) +
          ((2 : ℝ) ^ k)⁻¹ / (((2 : ℝ) ^ k)⁻¹ + 1)) ≤
          s * (((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ k)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm_le hterm_le) hd.s_nonneg
      _ = 2 * s * ((2 : ℝ) ^ k)⁻¹ := by ring
  have h2k_gt_k : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hsmall : 2 * s * ((2 : ℝ) ^ k)⁻¹ < 1 / 2 := by
    rw [mul_inv_lt_iff₀ h2k_pos]
    linarith
  linarith

/-- The successor map `(· + 1)` on $\mathbb{N}$ has no fixed point. -/
theorem not_exists_isFixedPt_succ : ¬ ∃ n : ℕ, Function.IsFixedPt (· + 1) n := by
  rintro ⟨n, hn⟩
  dsimp [Function.IsFixedPt] at hn
  omega

/-- Combined refutation of Remark 2.4 (`Bounded_orbits.tex`, lines 326–328):
`(ℕ, noTriangleSemimetricDist, (· + 1))` is a nonempty, nontrivial, complete, symmetric, definite
semimetric space with unique limits on which `(· + 1)` is a non-expansive Leader contraction
with bounded orbits, yet the $b$-metric triangle inequality fails for every $s \in \mathbb{R}$
and `(· + 1)` has no fixed point. -/
theorem remark_no_triangle_counterexample :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧
        (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
        (∀ u l₁ l₂, BMetric.ConvergesTo d u l₁ → BMetric.ConvergesTo d u l₂ → l₁ = l₂) ∧
        BMetric.IsComplete d ∧ IsNonexpansiveLeaderContraction d T ∧ HasBoundedOrbits d T ∧
        (∀ s : ℝ, ¬ BMetric.IsBMetric s d) ∧ ¬ ∃ z : X, Function.IsFixedPt T z :=
  ⟨ℕ, noTriangleSemimetricDist, (· + 1), ⟨0⟩, inferInstance,
    noTriangleSemimetricDist_nonneg, fun _ _ ↦ noTriangleSemimetricDist_eq_zero_iff,
    noTriangleSemimetricDist_symm,
    fun _ _ _ h₁ h₂ ↦ convergesTo_noTriangleSemimetricDist_unique h₁ h₂,
    isComplete_noTriangleSemimetricDist,
    ⟨isNonexpansive_noTriangleSemimetricDist, isLeaderContraction_noTriangleSemimetricDist⟩,
    hasBoundedOrbits_noTriangleSemimetricDist,
    not_isBMetric_noTriangleSemimetricDist, not_exists_isFixedPt_succ⟩

end ErrataCounterexamples

section NonVacuityWitnesses

/-- Standing-hypothesis witness at `s = 1`: `(ℝ, dist, fun x ↦ x / 2)` is a nontrivial complete
metric space on which `x ↦ x / 2` is non-constant, satisfies every contraction class in
Section 1.1, has bounded orbits, and fixes `0`. -/
theorem exists_nontrivial_complete_bMetric_fixedPt_s_one :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧ (∃ x y : X, T x ≠ T y) ∧
        BMetric.IsBMetric 1 d ∧ BMetric.IsComplete d ∧
        IsBoydWongContraction d T ∧ IsMatkowskiContraction d T ∧
        IsGeraghtyTypeIContraction d (fun _ ↦ (1 / 2 : ℝ)) T ∧
        IsGeraghtyTypeIIContraction d (fun _ ↦ (1 / 2 : ℝ)) T ∧
        IsMeirKeelerContractionB d T ∧ IsNonexpansiveLeaderContraction d T ∧
        HasBoundedOrbits d T ∧ ∃ z : X, Function.IsFixedPt T z := by
  let T : ℝ → ℝ := fun x ↦ x / 2
  have hdist : ∀ x y : ℝ, dist (T x) (T y) = (1 / 2 : ℝ) * dist x y := by
    intro x y
    simp only [T, Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hne : IsNonexpansive (dist : ℝ → ℝ → ℝ) T := by
    intro x y
    rw [hdist]
    linarith [dist_nonneg (x := x) (y := y)]
  have hGer : IsGeraghtyFunction (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
    refine ⟨fun _ _ ↦ by norm_num, fun u _ htend ↦ ?_⟩
    have hhalf : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at hhalf
  have hGerI : IsGeraghtyTypeIContraction (dist : ℝ → ℝ → ℝ) (fun _ ↦ (1 / 2 : ℝ)) T :=
    ⟨hGer, fun x y ↦ (hdist x y).le⟩
  have hz : Function.IsFixedPt T 0 := by simp [Function.IsFixedPt, T]
  refine ⟨ℝ, dist, T, ⟨0⟩, inferInstance, ⟨0, 2, by norm_num⟩,
    BMetric.isBMetric_dist, BMetric.isComplete_dist_iff.mpr inferInstance,
    ⟨fun t ↦ (1 / 2 : ℝ) * t, fun t ht ↦ by simp only [mem_Ici] at ht ⊢; positivity,
      Metric.isBoydWongGauge_const_mul (by norm_num), fun x y ↦ (hdist x y).le⟩,
    ⟨fun t ↦ (1 / 2 : ℝ) * t, isComparisonFunction_const_mul (by norm_num) (by norm_num),
      fun x y ↦ (hdist x y).le⟩,
    hGerI, hGerI.isGeraghtyTypeIIContraction,
    fun ε hε ↦ ⟨ε, hε, fun x y _ hxy ↦ by rw [hdist]; linarith⟩,
    ⟨hne, fun ε hε ↦ ⟨ε, hε, 1, le_rfl, fun x y hxy ↦ by
      simp only [Function.iterate_one]; rw [hdist]; linarith⟩⟩,
    hne.hasBoundedOrbits_of_isFixedPt BMetric.isBMetric_dist hz, ⟨0, hz⟩⟩

/-- Standing-hypothesis witness at `s = 2`: `(ℝ, BMetric.sqDist, fun x ↦ x / 2)` is a
nontrivial complete $b$-metric space with `s = 2` on which `x ↦ x / 2` is non-constant,
is a non-expansive Leader contraction, has bounded orbits, and fixes `0`. -/
theorem exists_nontrivial_complete_bMetric_fixedPt_s_two :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧ (∃ x y : X, T x ≠ T y) ∧
        BMetric.IsBMetric 2 d ∧ BMetric.IsComplete d ∧
        IsNonexpansiveLeaderContraction d T ∧ HasBoundedOrbits d T ∧
        ∃ z : X, Function.IsFixedPt T z := by
  let T : ℝ → ℝ := fun x ↦ x / 2
  have hsq : ∀ x y : ℝ, BMetric.sqDist (T x) (T y) = (1 / 4 : ℝ) * BMetric.sqDist x y := by
    intro x y
    simp only [T, BMetric.sqDist_apply]
    ring
  have hne : IsNonexpansive BMetric.sqDist T := by
    intro x y
    rw [hsq]
    linarith [BMetric.isBMetric_two_sqDist.nonneg x y]
  have hz : Function.IsFixedPt T 0 := by simp [Function.IsFixedPt, T]
  refine ⟨ℝ, BMetric.sqDist, T, ⟨0⟩, inferInstance, ⟨0, 2, by norm_num⟩,
    BMetric.isBMetric_two_sqDist, BMetric.isComplete_sqDist,
    ⟨hne, fun ε hε ↦ ⟨ε, hε, 1, le_rfl, fun x y hxy ↦ by
      simp only [Function.iterate_one]; rw [hsq]; linarith⟩⟩,
    hne.hasBoundedOrbits_of_isFixedPt BMetric.isBMetric_two_sqDist hz, ⟨0, hz⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_09074
