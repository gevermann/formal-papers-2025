module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.PrimitiveGap
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Zero-Temperature Pressure Convergence Speed (`arXiv:2501.10932`)

Defines the ultrametric $d(x, y) = 2^{-\min\{i \mid x_i \ne y_i\}}$ on one-sided shifts of finite
type `Dynamics.OneSidedMarkovSpace T`, the $\varepsilon$-Mañé and Mañé potentials $S^\varepsilon$,
$S$, the Aubry set $\Omega$, irreducible components $\Omega_i$, external transition costs
$S^{\mathrm{ext}}(j, i)$, max-plus cycle eigenvalues $\lambda(i_1, \dots, i_n)$, calibrated
subactions, and subshift topological entropy.

## Source correspondence
- `main.tex`:
  - Section 1.2 (lines 258–360): metric $d$, Definition `def-maneaubrymather` ($S$, $\Omega$),
    Definition `def-irreduaubry` (irreducible components $\Omega_i$), Definition `def-costs2`
    ($S^{\mathrm{ext}}(j, i)$), and max-plus eigenvalue $\lambda(i_1, \dots, i_n)$.
  - Section 2.1.1 (lines 422–424): $S^\varepsilon(x, y)$.
  - Section 2.2 (lines 638–640): calibrated subactions.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10932

section SftMetric

variable {ι : Type*} {T : ι → ι → Prop}

/-- Symbolic ultrametric $d(x, y) = 2^{-\min\{i \mid x_i \ne y_i\}}$ on one-sided SFTs. -/
@[expose] noncomputable def sftDist (x y : Dynamics.OneSidedMarkovSpace T) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, x.1 n ≠ y.1 n then (2 : ℝ) ^ (-(Nat.find h : ℤ)) else 0

lemma sftDist_def (x y : Dynamics.OneSidedMarkovSpace T) :
    sftDist x y =
      (by
        classical
        exact if h : ∃ n : ℕ, x.1 n ≠ y.1 n then (2 : ℝ) ^ (-(Nat.find h : ℤ)) else 0) :=
  rfl

@[simp] lemma sftDist_self (x : Dynamics.OneSidedMarkovSpace T) : sftDist x x = 0 := by
  classical
  simp [sftDist_def]

lemma sftDist_nonneg (x y : Dynamics.OneSidedMarkovSpace T) : 0 ≤ sftDist x y := by
  classical
  rw [sftDist_def]
  split_ifs
  · positivity
  · exact le_rfl

lemma sftDist_eq_zero_iff {x y : Dynamics.OneSidedMarkovSpace T} : sftDist x y = 0 ↔ x = y := by
  classical
  rw [sftDist_def]
  split_ifs with h
  · constructor
    · intro h0
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(Nat.find h : ℤ)) := by positivity
      linarith
    · intro hxy
      subst hxy
      exact absurd h (by simp)
  · push Not at h
    exact ⟨fun _ ↦ Subtype.ext (funext h), fun _ ↦ rfl⟩

lemma sftDist_pos_iff {x y : Dynamics.OneSidedMarkovSpace T} : 0 < sftDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h ↦ mt sftDist_eq_zero_iff.mpr h.2.symm,
    fun h ↦ ⟨sftDist_nonneg x y, fun h0 ↦ h (sftDist_eq_zero_iff.mp h0.symm)⟩⟩

lemma sftDist_symm (x y : Dynamics.OneSidedMarkovSpace T) : sftDist x y = sftDist y x := by
  classical
  rw [sftDist_def, sftDist_def]
  have hex : (∃ n : ℕ, x.1 n ≠ y.1 n) ↔ (∃ n : ℕ, y.1 n ≠ x.1 n) :=
    exists_congr fun _ ↦ ne_comm
  by_cases h : ∃ n : ℕ, x.1 n ≠ y.1 n
  · have h' : ∃ n : ℕ, y.1 n ≠ x.1 n := hex.mp h
    rw [dite_eq_left h, dite_eq_left h']
    congr 2
    have hle1 : Nat.find h ≤ Nat.find h' := Nat.find_le (p := fun n ↦ x.1 n ≠ y.1 n)
      (Nat.find_spec h').symm
    have hle2 : Nat.find h' ≤ Nat.find h := Nat.find_le (p := fun n ↦ y.1 n ≠ x.1 n)
      (Nat.find_spec h).symm
    exact congrArg Nat.cast (Nat.le_antisymm hle1 hle2)
  · have h' : ¬ ∃ n : ℕ, y.1 n ≠ x.1 n := mt hex.mpr h
    rw [dite_eq_right h, dite_eq_right h']

lemma sftDist_le_pow_iff {x y : Dynamics.OneSidedMarkovSpace T} {n : ℕ} :
    sftDist x y ≤ (2 : ℝ) ^ (-(n : ℤ)) ↔ Dynamics.OneSidedAgreesUpTo n x y := by
  classical
  rw [sftDist_def, Dynamics.oneSidedAgreesUpTo_iff]
  split_ifs with h
  · constructor
    · intro hle k hk
      by_contra hne
      have hfind : Nat.find h ≤ k := Nat.find_le hne
      have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(Nat.find h : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hlt : (2 : ℝ) ^ (-(n : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      linarith
    · intro hagree
      have hge : n ≤ Nat.find h := by
        by_contra hlt
        exact Nat.find_spec h (hagree _ (by omega))
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · push Not at h
    exact ⟨fun _ k _ ↦ h k, fun _ ↦ by positivity⟩

lemma sftDist_lt_pow_iff {x y : Dynamics.OneSidedMarkovSpace T} {n : ℕ} :
    sftDist x y < (2 : ℝ) ^ (-(n : ℤ)) ↔ Dynamics.OneSidedAgreesUpTo (n + 1) x y := by
  classical
  rw [sftDist_def, Dynamics.oneSidedAgreesUpTo_iff]
  split_ifs with h
  · constructor
    · intro hlt k hk
      by_contra hne
      have hfind : Nat.find h ≤ k := Nat.find_le hne
      have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(Nat.find h : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    · intro hagree
      have hge : n + 1 ≤ Nat.find h := by
        by_contra hlt
        exact Nat.find_spec h (hagree _ (by omega))
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  · push Not at h
    exact ⟨fun _ k _ ↦ h k, fun _ ↦ by positivity⟩

lemma sftDist_le_one (x y : Dynamics.OneSidedMarkovSpace T) : sftDist x y ≤ 1 := by
  simpa using (sftDist_le_pow_iff (n := 0)).mpr (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))

lemma sftDist_ultrametric (x y z : Dynamics.OneSidedMarkovSpace T) :
    sftDist x z ≤ max (sftDist x y) (sftDist y z) := by
  classical
  by_cases hxz : x = z
  · subst hxz; rw [sftDist_self]; exact le_sup_of_le_left (sftDist_nonneg x y)
  by_cases hxy : x = y
  · subst hxy; exact le_max_right _ _
  by_cases hyz : y = z
  · subst hyz; exact le_max_left _ _
  have h1 : ∃ n, x.1 n ≠ z.1 n := by
    by_contra h; push Not at h; exact hxz (Subtype.ext (funext h))
  have h2 : ∃ n, x.1 n ≠ y.1 n := by
    by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
  have h3 : ∃ n, y.1 n ≠ z.1 n := by
    by_contra h; push Not at h; exact hyz (Subtype.ext (funext h))
  rw [sftDist_def, dite_eq_left h1, sftDist_def, dite_eq_left h2, sftDist_def, dite_eq_left h3]
  have hmin : min (Nat.find h2) (Nat.find h3) ≤ Nat.find h1 := by
    by_contra hlt
    have hlt' : Nat.find h1 < min (Nat.find h2) (Nat.find h3) := Nat.lt_of_not_ge hlt
    have hlt1 : Nat.find h1 < Nat.find h2 := lt_of_lt_of_le hlt' (min_le_left _ _)
    have hlt2 : Nat.find h1 < Nat.find h3 := lt_of_lt_of_le hlt' (min_le_right _ _)
    have e1 : ¬ x.1 (Nat.find h1) ≠ y.1 (Nat.find h1) := Nat.find_min h2 hlt1
    have e2 : ¬ y.1 (Nat.find h1) ≠ z.1 (Nat.find h1) := Nat.find_min h3 hlt2
    push Not at e1 e2
    exact Nat.find_spec h1 (e1.trans e2)
  rcases le_total (Nat.find h2) (Nat.find h3) with hle | hle
  · rw [min_eq_left hle] at hmin
    exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · rw [min_eq_right hle] at hmin
    exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma sftDist_triangle (x y z : Dynamics.OneSidedMarkovSpace T) :
    sftDist x z ≤ sftDist x y + sftDist y z :=
  (sftDist_ultrametric x y z).trans
    (max_le (le_add_of_nonneg_right (sftDist_nonneg y z))
      (le_add_of_nonneg_left (sftDist_nonneg x y)))

/-- The `MetricSpace` induced by `sftDist`, sharing the exact product topology when `ι` is
discrete. -/
@[instance_reducible] noncomputable def sftMetricSpace [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) : MetricSpace (Dynamics.OneSidedMarkovSpace T) :=
  MetricSpace.ofDistTopology sftDist sftDist_self sftDist_symm sftDist_triangle
    (fun U ↦ by
      rw [isOpen_induced_iff]
      constructor
      · rintro ⟨V, hV, rfl⟩ x hx
        rw [isOpen_pi_iff] at hV
        obtain ⟨I, u, hu, hsub⟩ := hV x.1 hx
        let N := I.sup id
        refine ⟨(2 : ℝ) ^ (-(N : ℤ)), by positivity, fun y hy ↦ hsub fun i hi ↦ ?_⟩
        have hagree := sftDist_lt_pow_iff.mp hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
        rw [← hagree]
        exact (hu i hi).2
      · intro hU
        let V : Set (ℕ → ι) :=
          ⋃ (x : Dynamics.OneSidedMarkovSpace T) (_ : x ∈ U)
            (n : ℕ) (_ : ∀ y, sftDist x y < (2 : ℝ) ^ (-(n : ℤ)) → y ∈ U),
            {w : ℕ → ι | ∀ k ≤ n, w k = x.1 k}
        refine ⟨V, ?_, ?_⟩
        · refine isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦
            isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ ?_
          have heq : {w : ℕ → ι | ∀ k ≤ n, w k = x.1 k} =
              ⋂ k : Fin (n + 1), (fun w : ℕ → ι ↦ w k.1) ⁻¹' {x.1 k.1} := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h k ↦ h k.1 (Nat.le_of_lt_succ k.2),
              fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
          rw [heq]
          exact isOpen_iInter_of_finite fun k ↦
            (isOpen_discrete _).preimage (continuous_apply k.1)
        · ext y
          simp only [V, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨x, _, n, hball, hagree⟩
            refine hball y (sftDist_lt_pow_iff.mpr fun k hk ↦ ?_)
            exact (hagree k (by omega)).symm
          · intro hyU
            obtain ⟨ε, hε, hball⟩ := hU y hyU
            obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
            have hn' : (2 : ℝ) ^ (-(n : ℤ)) < ε := by
              simpa [one_div, inv_pow, zpow_neg, zpow_natCast] using hn
            exact ⟨y, hyU, n, fun z hz ↦ hball z (hz.trans hn'), fun _ _ ↦ rfl⟩)
    (fun _ _ ↦ sftDist_eq_zero_iff.mp)

lemma isOneSidedHolder_half_of_lipschitzWith {K : ℝ≥0}
    {f : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hf : ∀ x y : Dynamics.OneSidedMarkovSpace T, |f x - f y| ≤ (K : ℝ) * sftDist x y)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Dynamics.IsOneSidedHolder (1 / 2) f := by
  rw [Dynamics.isOneSidedHolder_iff]
  refine ⟨by norm_num, ⟨max B 0, by rintro _ ⟨x, rfl⟩; exact (hB x).trans (le_max_left B 0)⟩,
    ⟨(K : ℝ), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n), Dynamics.oneSidedVar_def]
  refine Real.sSup_le (fun _ ⟨x, y, hagree, hr⟩ ↦ ?_)
    (mul_nonneg K.2 (pow_nonneg (by norm_num) n))
  rw [hr]
  calc |f x - f y| ≤ (K : ℝ) * sftDist x y := hf x y
    _ ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_left (sftDist_le_pow_iff.mpr hagree) K.2
    _ = (K : ℝ) * (1 / 2 : ℝ) ^ n := by
        simp [one_div, inv_pow, zpow_neg, zpow_natCast]

lemma abs_sub_le_oneSidedHolderSeminorm_mul_sftDist
    {f : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hf : Dynamics.IsOneSidedHolder (1 / 2) f) (x y : Dynamics.OneSidedMarkovSpace T) :
    |f x - f y| ≤ Dynamics.oneSidedHolderSeminorm (1 / 2) f * sftDist x y := by
  classical
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ k, x.1 k ≠ y.1 k := by
      by_contra h; push Not at h; exact hxy (Subtype.ext (funext h))
    have hr : sftDist x y = (2 : ℝ) ^ (-(Nat.find hex : ℤ)) := by
      rw [sftDist_def, dite_eq_left hex]
    have hagree : Dynamics.OneSidedAgreesUpTo (Nat.find hex) x y :=
      sftDist_le_pow_iff.mp (le_of_eq hr)
    have hle := Dynamics.abs_sub_le_oneSidedHolderSeminorm_mul_pow hf hagree
    rwa [show (1 / 2 : ℝ) ^ (Nat.find hex) = sftDist x y by
      rw [hr, zpow_neg, zpow_natCast, one_div, inv_pow]] at hle

end SftMetric

section ManeAndAubry

variable {ι : Type*}

/-- The $\varepsilon$-approximating Mañé potential
$S^\varepsilon(x, y) := \sup \{ S_n(A)(z) \mid n \ge 1,\ \sigma^n(z) = y,\ d(x, z) < \varepsilon \}$
valued in `WithBot ℝ` (so empty or $-\infty$ limits are represented by `⊥`). -/
@[expose] noncomputable def manePotentialEps (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (ε : ℝ) (x y : Dynamics.OneSidedMarkovSpace T) : WithBot ℝ :=
  ⨆ (n : ℕ) (_ : 1 ≤ n) (z : Dynamics.OneSidedMarkovSpace T)
    (_ : (Dynamics.oneSidedMarkovShift T)^[n] z = y) (_ : sftDist x z < ε),
    ((birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z : ℝ) : WithBot ℝ)

lemma manePotentialEps_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (ε : ℝ) (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotentialEps T A ε x y =
      ⨆ (n : ℕ) (_ : 1 ≤ n) (z : Dynamics.OneSidedMarkovSpace T)
        (_ : (Dynamics.oneSidedMarkovShift T)^[n] z = y) (_ : sftDist x z < ε),
        ((birkhoffSum (Dynamics.oneSidedMarkovShift T) A n z : ℝ) : WithBot ℝ) := rfl

/-- The Mañé potential $S(x, y) := \lim_{\varepsilon \to 0^+} S^\varepsilon(x, y)$ associated to
$A$ (Definition `def-maneaubrymather`). -/
@[expose] noncomputable def manePotential (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x y : Dynamics.OneSidedMarkovSpace T) : WithBot ℝ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), manePotentialEps T A ε x y

lemma manePotential_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x y : Dynamics.OneSidedMarkovSpace T) :
    manePotential T A x y = ⨅ (ε : ℝ) (_ : 0 < ε), manePotentialEps T A ε x y := rfl

/-- The Aubry set $\Omega := \{x \in X \mid S(x, x) = 0\}$ (Definition `def-maneaubrymather`). -/
@[expose] def aubrySet (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    Set (Dynamics.OneSidedMarkovSpace T) :=
  {x | manePotential T A x x = (0 : WithBot ℝ)}

lemma aubrySet_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ) :
    aubrySet T A = {x | manePotential T A x x = (0 : WithBot ℝ)} := rfl

@[simp] lemma mem_aubrySet_iff {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {x : Dynamics.OneSidedMarkovSpace T} :
    x ∈ aubrySet T A ↔ manePotential T A x x = (0 : WithBot ℝ) := Iff.rfl

/-- Equivalence relation $x \sim y \iff S(x, y) + S(y, x) = 0$ on the Aubry set $\Omega$
(Definition `def-irreduaubry`). -/
@[expose] def aubryRel (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x y : Dynamics.OneSidedMarkovSpace T) : Prop :=
  manePotential T A x y + manePotential T A y x = (0 : WithBot ℝ)

lemma aubryRel_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x y : Dynamics.OneSidedMarkovSpace T) :
    aubryRel T A x y = (manePotential T A x y + manePotential T A y x = (0 : WithBot ℝ)) := rfl

@[simp] lemma aubryRel_iff {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {x y : Dynamics.OneSidedMarkovSpace T} :
    aubryRel T A x y ↔ manePotential T A x y + manePotential T A y x = (0 : WithBot ℝ) := Iff.rfl

/-- An irreducible component $\Omega_i \subseteq \Omega$ is a nonempty equivalence class of
`aubryRel` inside the Aubry set (Definition `def-irreduaubry`). -/
@[expose] def IsIrreducibleComponent (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) : Prop :=
  ∃ x ∈ aubrySet T A, C = {y | aubryRel T A x y}

lemma isIrreducibleComponent_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) :
    IsIrreducibleComponent T A C = ∃ x ∈ aubrySet T A, C = {y | aubryRel T A x y} := rfl

/-- External transition cost $S^{\mathrm{ext}}(j, i)$ from irreducible component $\Omega_j$ to
irreducible component $\Omega_i$ (Definition `def-costs2`). -/
@[expose] noncomputable def externalCost (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (C_j C_i : Set (Dynamics.OneSidedMarkovSpace T)) : WithBot ℝ :=
  ⨅ x ∈ C_i, ⨆ (z : Dynamics.OneSidedMarkovSpace T)
    (_ : Dynamics.oneSidedMarkovShift T z = x) (_ : z ∉ C_i) (y ∈ C_j),
    manePotential T A y z + (A z : WithBot ℝ)

lemma externalCost_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    (C_j C_i : Set (Dynamics.OneSidedMarkovSpace T)) :
    externalCost T A C_j C_i =
      ⨅ x ∈ C_i, ⨆ (z : Dynamics.OneSidedMarkovSpace T)
        (_ : Dynamics.oneSidedMarkovShift T z = x) (_ : z ∉ C_i) (y ∈ C_j),
        manePotential T A y z + (A z : WithBot ℝ) := rfl

/-- Cycle mean $(S^{\mathrm{ext}}(c_2, c_1) + \dots + S^{\mathrm{ext}}(c_1, c_k)) / k$ along a
finite cycle $c : \mathrm{Fin}\ k \to \mathrm{Set}\ X$, valued in `WithBot ℝ`. -/
@[expose] noncomputable def maxPlusCycleMean (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    {k : ℕ} (c : Fin k → Set (Dynamics.OneSidedMarkovSpace T)) : WithBot ℝ :=
  if k = 0 then ⊥
  else WithBot.map (· / (k : ℝ))
    (∑ r : Fin k,
      externalCost T A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        rintro rfl; exact Fin.elim0 r))⟩) (c r))

lemma maxPlusCycleMean_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    {k : ℕ} (c : Fin k → Set (Dynamics.OneSidedMarkovSpace T)) :
    maxPlusCycleMean T A c =
      if k = 0 then ⊥
      else WithBot.map (· / (k : ℝ))
        (∑ r : Fin k,
          externalCost T A (c ⟨(r.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
            rintro rfl; exact Fin.elim0 r))⟩) (c r)) := rfl

/-- Max-plus eigenvalue $\lambda(i_1, \dots, i_n)$ of the transition matrix
$(S^{\mathrm{ext}}(i_l, i_k))_{k, l}$ valued in `WithBot ℝ` (Section 1.2, lines 354–358). -/
@[expose] noncomputable def maxPlusEigenvalue (T : ι → ι → Prop)
    (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    {n : ℕ} (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T)) : WithBot ℝ :=
  sSup {r : WithBot ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (idx : Fin k ↪ Fin n),
    r = maxPlusCycleMean T A (C ∘ idx)}

lemma maxPlusEigenvalue_def (T : ι → ι → Prop) (A : Dynamics.OneSidedMarkovSpace T → ℝ)
    {n : ℕ} (C : Fin n → Set (Dynamics.OneSidedMarkovSpace T)) :
    maxPlusEigenvalue T A C =
      sSup {r : WithBot ℝ | ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n) (idx : Fin k ↪ Fin n),
        r = maxPlusCycleMean T A (C ∘ idx)} := rfl

/-- A calibrated subaction for $A$: a Lipschitz continuous function $V : X \to \mathbb{R}$
satisfying $\max_{\sigma(z) = x} (A(z) + V(z)) = V(x)$ for all $x \in X$ (Section 2.2). -/
@[expose] def IsCalibratedSubaction (T : ι → ι → Prop)
    (A V : Dynamics.OneSidedMarkovSpace T → ℝ) : Prop :=
  Dynamics.IsOneSidedHolder (1 / 2) V ∧
    ∀ x : Dynamics.OneSidedMarkovSpace T,
      (⨆ (z : Dynamics.OneSidedMarkovSpace T) (_ : Dynamics.oneSidedMarkovShift T z = x),
        ((A z + V z : ℝ) : WithBot ℝ)) = (V x : WithBot ℝ)

lemma isCalibratedSubaction_def (T : ι → ι → Prop)
    (A V : Dynamics.OneSidedMarkovSpace T → ℝ) :
    IsCalibratedSubaction T A V =
      (Dynamics.IsOneSidedHolder (1 / 2) V ∧
        ∀ x : Dynamics.OneSidedMarkovSpace T,
          (⨆ (z : Dynamics.OneSidedMarkovSpace T) (_ : Dynamics.oneSidedMarkovShift T z = x),
            ((A z + V z : ℝ) : WithBot ℝ)) = (V x : WithBot ℝ)) := rfl

/-- Admissibility of a finite word `w : Fin N → ι` inside a subset $K \subseteq \Sigma_T^+$. -/
@[expose] def IsSubshiftWord (T : ι → ι → Prop) (K : Set (Dynamics.OneSidedMarkovSpace T))
    (N : ℕ) (w : Fin N → ι) : Prop :=
  ∃ x ∈ K, ∀ j : Fin N, x.1 j.1 = w j

lemma isSubshiftWord_def (T : ι → ι → Prop) (K : Set (Dynamics.OneSidedMarkovSpace T))
    (N : ℕ) (w : Fin N → ι) :
    IsSubshiftWord T K N w = (∃ x ∈ K, ∀ j : Fin N, x.1 j.1 = w j) := rfl

/-- Number of length-$N$ words occurring in $K \subseteq \Sigma_T^+$. -/
@[expose] noncomputable def subshiftWordCount (T : ι → ι → Prop)
    (K : Set (Dynamics.OneSidedMarkovSpace T)) (N : ℕ) : ℕ :=
  Nat.card {w : Fin N → ι // IsSubshiftWord T K N w}

lemma subshiftWordCount_def (T : ι → ι → Prop) (K : Set (Dynamics.OneSidedMarkovSpace T))
    (N : ℕ) :
    subshiftWordCount T K N = Nat.card {w : Fin N → ι // IsSubshiftWord T K N w} := rfl

/-- Topological entropy $h_{\mathrm{top}}(K) := \inf_{n \ge 1} \frac{1}{n} \log N_n(K)$ of a
subshift $K \subseteq \Sigma_T^+$. -/
@[expose] noncomputable def subshiftEntropy (T : ι → ι → Prop)
    (K : Set (Dynamics.OneSidedMarkovSpace T)) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (subshiftWordCount T K n) / (n : ℝ)) '' Set.Ici 1)

lemma subshiftEntropy_def (T : ι → ι → Prop) (K : Set (Dynamics.OneSidedMarkovSpace T)) :
    subshiftEntropy T K =
      sInf ((fun n : ℕ ↦ Real.log (subshiftWordCount T K n) / (n : ℝ)) '' Set.Ici 1) := rfl

end ManeAndAubry

end Papers.arxiv_2501_10932
