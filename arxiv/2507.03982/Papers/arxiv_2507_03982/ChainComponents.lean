module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital H. Joshi and Ekta Shah,
"Topological (F,G)-shadowing property", arXiv:2507.03982 (v1),
https://arxiv.org/abs/2507.03982. Original paper copyright (c) 2025 Shital H. Joshi and
Ekta Shah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and
Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2507_03982/README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import Papers.arxiv_2507_03982.ChainApproximation

import Papers.arxiv_2507_03982.Families

/-!
# Chain-Reachability Components and Closed-Chain Period GCD

This module formalizes Definition 3.7, Lemma 3.8, and Lemma 3.9
(L258–278) of Shital H. Joshi and Ekta Shah, *Topological $(\mathscr{F}, \mathscr{G})$-shadowing
property* (`arXiv:2507.03982v1`), covering the chain-reachability relations on the chain-recurrent
set $\mathrm{CR}(f)$, sharpness counterexamples, clopen component decompositions, uniform
bidirectional chain-length bounds, and the invariance of the greatest common divisor of
closed-chain lengths across components:

1. **Chain-reachability relations on $\mathrm{CR}(f)$ and sharpness counterexamples**
   (Definition 3.7 and Lemma 3.8):
   ambient (`AmbientChainRel`) and internal (`ChainRecurrentRel`) chain-reachability on
   $\mathrm{CR}(f)$, their equality when $\mathrm{CR}(f) = X$
   (`ambientChainRel_eq_chainRecurrentRel_of_eq_univ`), compact Hausdorff surjective
   counterexamples on $[0, 1]$ and `Bool` (`not_symmetric_ambientChainRel_unitInterval_sq`,
   `not_symmetric_chainRecurrentRel_bool_id`), and repaired equivalence, clopen-class, and
   finite-quotient theorems both for open symmetric entourages on compact uniform spaces and for
   symmetric entourages on compact Hausdorff uniform spaces.
2. **Mutual chain-reachability components and uniform length bounds** (Lemma 3.8):
   for any entourage $D \in \mathcal{U}$ on a compact uniform space, mutual internal
   chain-reachability (`MutualChainRecurrentRel`) is an equivalence relation decomposing
   $\mathrm{CR}(f)$ into finitely many clopen components with uniform bidirectional chain-length
   bounds (`exists_uniform_bound_mutualChainRecurrentClass`).
3. **Closed-chain lengths and invariance of positive period GCD** (Lemma 3.9):
   additive closure and nonemptiness of `closedChainLengthsInCR`, and constancy of its positive
   greatest common divisor across each mutual component and each repaired equivalence class
   (`exists_pos_gcd_closedChainLengthsInCR_on_mutualClass`,
   `exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm`,
   `exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm`).

## Main declarations

- `AmbientChainRel`, `ChainRecurrentRel`,
  `ambientChainRel_eq_chainRecurrentRel_of_eq_univ`,
  `not_symmetric_ambientChainRel_unitInterval_sq`,
  `not_symmetric_chainRecurrentRel_bool_id`.
- `isOpen_chainRecurrentClass`,
  `symmetric_chainRecurrentRel_of_isOpen_isSymm`,
  `equivalence_chainRecurrentRel_of_isOpen_isSymm`,
  `isClopen_chainRecurrentClass_of_isOpen_isSymm`,
  `finite_chainRecurrentClasses_of_isOpen_isSymm`,
  `symmetric_chainRecurrentRel_of_t2Space_isSymm`,
  `equivalence_chainRecurrentRel_of_t2Space_isSymm`,
  `isClopen_chainRecurrentClass_of_t2Space_isSymm`,
  `finite_chainRecurrentClasses_of_t2Space_isSymm`.
- `MutualChainRecurrentRel`, `equivalence_mutualChainRecurrentRel`,
  `mutualChainRecurrentRel_eq_chainRecurrentRel_of_symmetric`,
  `mutualChainRecurrentClass_eq_biUnion_chainRecurrentClass`,
  `isOpen_mutualChainRecurrentClass`, `isClopen_mutualChainRecurrentClass`,
  `finite_mutualChainRecurrentClasses`,
  `exists_uniform_bound_mutualChainRecurrentClass`.
- `closedChainLengthsInCR`, `add_mem_closedChainLengthsInCR`,
  `exists_pos_mem_closedChainLengthsInCR`,
  `exists_pos_gcd_closedChainLengthsInCR_on_mutualClass`,
  `exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm`,
  `exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm`.

## Source correspondence

Corresponds to `Draft_7.tex`:
- Section 3, Definition 3.7 (L258–260): `AmbientChainRel`, `ChainRecurrentRel`.
- Section 3, Lemma 3.8 (`\label{6L-1}`, L263–272):
  `isOpen_chainRecurrentClass`, `equivalence_chainRecurrentRel_of_isOpen_isSymm`,
  `isClopen_chainRecurrentClass_of_isOpen_isSymm`,
  `finite_chainRecurrentClasses_of_isOpen_isSymm`,
  `equivalence_chainRecurrentRel_of_t2Space_isSymm`,
  `isClopen_chainRecurrentClass_of_t2Space_isSymm`,
  `finite_chainRecurrentClasses_of_t2Space_isSymm`, `MutualChainRecurrentRel`,
  `equivalence_mutualChainRecurrentRel`, `isClopen_mutualChainRecurrentClass`,
  `finite_mutualChainRecurrentClasses`.
- Section 3, Lemma 3.9 (`\label{L5}`, L276–278):
  `closedChainLengthsInCR`,
  `exists_pos_gcd_closedChainLengthsInCR_on_mutualClass`,
  `exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm`,
  `exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm`.

## Formalization notes

- **Statement discrepancies in Definition 3.7 and Lemma 3.8 (`\label{6L-1}`, L258–272)**:
  1. Definition 3.7 states $x \sim_D y$ via ambient $D$-chains in $X$, whereas L269 and L277
     (matching Oprocha, Lemma 3.5) require chains inside $\mathrm{CR}(f)$, as witnessed on $[0, 1]$
     under $t \mapsto t^2$ (`not_symmetric_ambientChainRel_unitInterval_sq`). When
     $\mathrm{CR}(f) = X$ (as in Theorem 3.3), the two relations coincide.
  2. For asymmetric entourages $D \in \mathcal{U}$, internal chain-reachability need not be
     symmetric (`not_symmetric_chainRecurrentRel_bool_id`), and L269 uses openness of $D$
     around $(f(x), y) \in D$. Symmetry and equivalence of `ChainRecurrentRel` hold for open
     symmetric entourages on any compact uniform space and for symmetric entourages on any compact
     Hausdorff uniform space, while `MutualChainRecurrentRel` unconditionally provides clopen
     finite components and satisfies Lemma 3.9 for all $D \in \mathcal{U}$.
-/

namespace Papers.arxiv_2507_03982

@[expose] public section

open Filter Function Set TopologicalSpace Dynamics
open scoped Topology Uniformity SetRel

/-! ### 1. Chain-Reachability Relations on `chainRecurrentSet f` and Counterexamples -/

section ChainReachabilityRelations

section BasicRel

variable {X : Type*} [UniformSpace X]

/-- Ambient chain-reachability relation on `chainRecurrentSet f`: `x` relates to `y` if there
exists a positive-length `D`-chain from `x` to `y` in the ambient space `X`. -/
def AmbientChainRel (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) : Prop :=
  IsUniformChainFromTo f D x.1 y.1

lemma ambientChainRel_def (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) :
    AmbientChainRel f D x y = IsUniformChainFromTo f D x.1 y.1 := rfl

@[simp, grind =]
lemma ambientChainRel_iff {f : X → X} {D : Set (X × X)} {x y : chainRecurrentSet f} :
    AmbientChainRel f D x y ↔ IsUniformChainFromTo f D x.1 y.1 := Iff.rfl

/-- Reflexivity of `AmbientChainRel` for any entourage `D ∈ 𝓤 X`. -/
theorem AmbientChainRel.refl {f : X → X} {D : Set (X × X)} (hD : D ∈ 𝓤 X)
    (x : chainRecurrentSet f) : AmbientChainRel f D x x :=
  isChainRecurrentPt_iff_forall_isUniformChainFromTo.mp (mem_chainRecurrentSet_iff.mp x.2) D hD

/-- Transitivity of `AmbientChainRel` via chain concatenation. -/
theorem AmbientChainRel.trans {f : X → X} {D : Set (X × X)} {x y z : chainRecurrentSet f}
    (hxy : AmbientChainRel f D x y) (hyz : AmbientChainRel f D y z) : AmbientChainRel f D x z :=
  IsUniformChainFromTo.trans hxy hyz

/-- Monotonicity of `AmbientChainRel` in the relation `D`. -/
theorem AmbientChainRel.mono {f : X → X} {D₁ D₂ : Set (X × X)} {x y : chainRecurrentSet f}
    (h : AmbientChainRel f D₁ x y) (hD : D₁ ⊆ D₂) : AmbientChainRel f D₂ x y :=
  IsUniformChainFromTo.mono h hD

/-- Internal chain-reachability relation on `chainRecurrentSet f`: `x` relates to `y` if there
exists a positive-length `D`-chain from `x` to `y` whose vertices all lie in
`chainRecurrentSet f`. -/
def ChainRecurrentRel (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) : Prop :=
  IsUniformChainInFromTo f D (chainRecurrentSet f) x.1 y.1

lemma chainRecurrentRel_def (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) :
    ChainRecurrentRel f D x y = IsUniformChainInFromTo f D (chainRecurrentSet f) x.1 y.1 := rfl

@[simp, grind =]
lemma chainRecurrentRel_iff {f : X → X} {D : Set (X × X)} {x y : chainRecurrentSet f} :
    ChainRecurrentRel f D x y ↔
      IsUniformChainInFromTo f D (chainRecurrentSet f) x.1 y.1 := Iff.rfl

/-- Internal chain-reachability implies ambient chain-reachability on `chainRecurrentSet f`. -/
theorem ChainRecurrentRel.ambientChainRel {f : X → X} {D : Set (X × X)}
    {x y : chainRecurrentSet f} (h : ChainRecurrentRel f D x y) : AmbientChainRel f D x y :=
  IsUniformChainInFromTo.isUniformChainFromTo h

/-- Monotonicity of `ChainRecurrentRel` in the relation `D`. -/
theorem ChainRecurrentRel.mono {f : X → X} {D₁ D₂ : Set (X × X)} {x y : chainRecurrentSet f}
    (h : ChainRecurrentRel f D₁ x y) (hD : D₁ ⊆ D₂) : ChainRecurrentRel f D₂ x y :=
  IsUniformChainInFromTo.mono h hD Subset.rfl

/-- Reflexivity of `ChainRecurrentRel` on a compact uniform space for any continuous self-map
`f : X → X` and any entourage `D ∈ 𝓤 X`. -/
theorem ChainRecurrentRel.refl [CompactSpace X] {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (x : chainRecurrentSet f) : ChainRecurrentRel f D x x :=
  exists_closedChain_in_chainRecurrentSet hf x.2 hD

/-- Transitivity of `ChainRecurrentRel` via chain concatenation inside `chainRecurrentSet f`. -/
theorem ChainRecurrentRel.trans {f : X → X} {D : Set (X × X)} {x y z : chainRecurrentSet f}
    (hxy : ChainRecurrentRel f D x y) (hyz : ChainRecurrentRel f D y z) :
    ChainRecurrentRel f D x z :=
  IsUniformChainInFromTo.trans hxy hyz

/-- When every point of `X` is chain recurrent (`chainRecurrentSet f = Set.univ`), ambient
chain-reachability `AmbientChainRel` and internal chain-reachability `ChainRecurrentRel` coincide
identically. -/
theorem ambientChainRel_eq_chainRecurrentRel_of_eq_univ {f : X → X}
    (hCR : chainRecurrentSet f = Set.univ) (D : Set (X × X)) :
    AmbientChainRel f D = ChainRecurrentRel f D := by
  ext x y; simp [hCR]

end BasicRel

/-- Standing-assumption counterexample for ambient chains: for the continuous surjective squaring
map `t ↦ t ^ 2` on the compact Hausdorff unit interval `Set.Icc (0 : ℝ) 1` and the open symmetric
entourage `D = {p | dist p.1 p.2 < 1 / 4}`, the chain-recurrent set equals `{0, 1}`, and `1` reaches
`0` by an ambient `D`-chain while `0` cannot reach `1`, so `AmbientChainRel` is neither symmetric
nor an equivalence relation. -/
theorem not_symmetric_ambientChainRel_unitInterval_sq :
    let sqIcc : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun t ↦ ⟨t.1 ^ 2, sq_nonneg t.1, pow_le_one₀ t.2.1 t.2.2⟩
    let D : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := {p | dist p.1 p.2 < 1 / 4}
    Continuous sqIcc ∧ Function.Surjective sqIcc ∧ D ∈ 𝓤 (Set.Icc (0 : ℝ) 1) ∧
      IsOpen D ∧ SetRel.IsSymm D ∧
      chainRecurrentSet sqIcc =
        {⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩} ∧
      ¬ Std.Symm (AmbientChainRel sqIcc D) ∧
      ¬ Equivalence (AmbientChainRel sqIcc D) := by
  intro sqIcc D
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hcont : Continuous sqIcc := (continuous_subtype_val.pow 2).subtype_mk _
  have hsurj : Function.Surjective sqIcc := fun y ↦
    ⟨⟨√y.1, Real.sqrt_nonneg y.1, Real.sqrt_le_one.mpr y.2.2⟩, Subtype.ext (Real.sq_sqrt y.2.1)⟩
  have hD_mem : D ∈ 𝓤 (Set.Icc (0 : ℝ) 1) := Metric.dist_mem_uniformity (by norm_num)
  have hD_open : IsOpen D := isOpen_lt continuous_dist continuous_const
  have hD_symm : SetRel.IsSymm D :=
    ⟨fun {a b} h ↦ by simpa only [D, SetRel.mem_inv, mem_ofPred_eq, dist_comm] using h⟩
  have hfix_CR : ∀ p : Set.Icc (0 : ℝ) 1, sqIcc p = p → p ∈ chainRecurrentSet sqIcc := fun p hp ↦
    mem_chainRecurrentSet_iff.mpr
      (isChainRecurrentPt_iff_forall_isUniformChainFromTo.mpr fun E hE ↦
        isUniformChainFromTo_iff.mpr ⟨1, fun _ ↦ p, Nat.zero_lt_one, rfl, rfl,
          isUniformChain_iff.mpr fun _ _ ↦ hp.symm ▸ refl_mem_uniformity hE⟩)
  have hp0_CR : p0 ∈ chainRecurrentSet sqIcc := hfix_CR p0 (by ext; norm_num [sqIcc, p0])
  have hp1_CR : p1 ∈ chainRecurrentSet sqIcc := hfix_CR p1 (by ext; norm_num [sqIcc, p1])
  have hCR_eq : chainRecurrentSet sqIcc = {p0, p1} := by
    refine Subset.antisymm ?_ (by intro x hx; rcases hx with rfl | rfl; exacts [hp0_CR, hp1_CR])
    intro t ht
    by_contra hne
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h ↦ hne.1 (Subtype.ext h.symm))
    have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ hne.2 (Subtype.ext h))
    have hsq_lt : t.1 ^ 2 < t.1 := by nlinarith
    let a : ℝ := (t.1 + t.1 ^ 2) / 2
    have ha_def : a = (t.1 + t.1 ^ 2) / 2 := rfl
    have ha_pos : 0 < a := by nlinarith
    have ha_lt1 : a < 1 := by nlinarith
    have ha_sq : a ^ 2 < a := by nlinarith
    let ε : ℝ := min (a - t.1 ^ 2) (a - a ^ 2)
    have hε_pos : 0 < ε := lt_min (by nlinarith) (by nlinarith)
    let E : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := {p | dist p.1 p.2 < ε}
    obtain ⟨n, c, hn, hc0, hcn, hc⟩ := isUniformChainFromTo_iff.mp
      (isChainRecurrentPt_iff_forall_isUniformChainFromTo.mp (mem_chainRecurrentSet_iff.mp ht) E
        (Metric.dist_mem_uniformity hε_pos))
    have hlt_a : ∀ k : ℕ, k + 1 ≤ n → (c (k + 1)).1 < a := by
      intro k
      induction k with
      | zero =>
        intro _
        have hstep : dist (sqIcc (c 0)).1 (c 1).1 < ε := isUniformChain_iff.mp hc 0 hn
        rw [hc0, Real.dist_eq] at hstep
        have habs := (abs_lt.mp (lt_of_lt_of_le hstep (min_le_left _ _))).1
        dsimp only [sqIcc] at habs; linarith
      | succ k ih =>
        intro hk2
        have hprev : (c (k + 1)).1 < a := ih (by omega)
        have hsq_prev : (c (k + 1)).1 ^ 2 < a ^ 2 := by nlinarith [(c (k + 1)).2.1]
        have hstep : dist (sqIcc (c (k + 1))).1 (c (k + 2)).1 < ε :=
          isUniformChain_iff.mp hc (k + 1) (by omega)
        rw [Real.dist_eq] at hstep
        have habs := (abs_lt.mp (lt_of_lt_of_le hstep (min_le_right _ _))).1
        dsimp only [sqIcc] at habs; linarith
    have hcn_lt : (c ((n - 1) + 1)).1 < a := hlt_a (n - 1) (by omega)
    rw [show (n - 1) + 1 = n by omega, hcn] at hcn_lt; linarith
  have h10 : AmbientChainRel sqIcc D ⟨p1, hp1_CR⟩ ⟨p0, hp0_CR⟩ := by
    let c : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
      match i with
      | 0 => p1 | 1 => ⟨7 / 8, by norm_num, by norm_num⟩
      | 2 => ⟨49 / 64, by norm_num, by norm_num⟩ | 3 => ⟨1 / 2, by norm_num, by norm_num⟩
      | 4 => ⟨1 / 4, by norm_num, by norm_num⟩ | _ => p0
    refine ambientChainRel_iff.mpr (isUniformChainFromTo_iff.mpr
      ⟨5, c, by omega, rfl, rfl, isUniformChain_iff.mpr fun i hi ↦ ?_⟩)
    change dist (sqIcc (c i)).1 (c (i + 1)).1 < 1 / 4; rw [Real.dist_eq]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num [c, sqIcc, p0, p1]
  have hnot01 : ¬ AmbientChainRel sqIcc D ⟨p0, hp0_CR⟩ ⟨p1, hp1_CR⟩ := by
    intro h01
    obtain ⟨n, c, _, hc0, hcn, hc⟩ := isUniformChainFromTo_iff.mp (ambientChainRel_iff.mp h01)
    have hle_half : ∀ i ≤ n, (c i).1 ≤ 1 / 2 := by
      intro i
      induction i with
      | zero => intro _; rw [hc0]; norm_num [p0]
      | succ i ih =>
        intro hi1
        have hci : (c i).1 ≤ 1 / 2 := ih (by omega)
        have hsq : (c i).1 ^ 2 ≤ 1 / 4 := by nlinarith [(c i).2.1]
        have hstep : dist (sqIcc (c i)).1 (c (i + 1)).1 < 1 / 4 :=
          isUniformChain_iff.mp hc i (by omega)
        rw [Real.dist_eq] at hstep
        have habs := (abs_lt.mp hstep).1
        dsimp only [sqIcc] at habs; linarith
    have h1_le : (1 : ℝ) ≤ 1 / 2 := by simpa [hcn, p1] using hle_half n le_rfl
    norm_num at h1_le
  have hnsymm : ¬ Std.Symm (AmbientChainRel sqIcc D) := fun hsymm ↦ hnot01 (hsymm.symm _ _ h10)
  exact ⟨hcont, hsurj, hD_mem, hD_open, hD_symm, hCR_eq, hnsymm,
    fun heq ↦ hnsymm ⟨fun _ _ h ↦ heq.symm h⟩⟩

/-- Asymmetric-entourage counterexample for internal chains: for the continuous surjective identity
map `id : Bool → Bool` on the compact Hausdorff space `Bool`, `chainRecurrentSet id = Set.univ`, and
`D = {(false, false), (true, true), (false, true)}` is an entourage in `𝓤 Bool` for which
`ChainRecurrentRel id D` is neither symmetric nor an equivalence relation. -/
theorem not_symmetric_chainRecurrentRel_bool_id :
    let D : Set (Bool × Bool) := {(false, false), (true, true), (false, true)}
    Continuous (id : Bool → Bool) ∧ Function.Surjective (id : Bool → Bool) ∧
      chainRecurrentSet (id : Bool → Bool) = Set.univ ∧ D ∈ 𝓤 Bool ∧
      ¬ Std.Symm (ChainRecurrentRel (id : Bool → Bool) D) ∧
      ¬ Equivalence (ChainRecurrentRel (id : Bool → Bool) D) := by
  intro D
  have hCR : chainRecurrentSet (id : Bool → Bool) = Set.univ := by
    ext b
    simp only [mem_chainRecurrentSet_iff, isChainRecurrentPt_iff_forall_isUniformChainFromTo,
      isUniformChainFromTo_iff, isUniformChain_iff, id_eq, Set.mem_univ, iff_true]
    exact fun E hE ↦ ⟨1, fun _ ↦ b, Nat.zero_lt_one, rfl, rfl, fun _ _ ↦ refl_mem_uniformity hE⟩
  have hD : D ∈ 𝓤 Bool := by
    change D ∈ 𝓟 SetRel.id; rw [Filter.mem_principal]
    rintro ⟨a, b⟩ hab; rw [SetRel.mem_id] at hab; subst hab; cases a <;> simp [D]
  have hf_CR : false ∈ chainRecurrentSet (id : Bool → Bool) := by simp [hCR]
  have ht_CR : true ∈ chainRecurrentSet (id : Bool → Bool) := by simp [hCR]
  have hft : ChainRecurrentRel (id : Bool → Bool) D ⟨false, hf_CR⟩ ⟨true, ht_CR⟩ := by
    let c : ℕ → Bool := fun i ↦ if i = 0 then false else true
    refine chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
      ⟨1, c, Nat.zero_lt_one, rfl, rfl, fun _ _ ↦ by simp [hCR],
        isUniformChain_iff.mpr fun i hi ↦ ?_⟩)
    rw [show i = 0 by omega]; simp [c, D]
  have hnottf : ¬ ChainRecurrentRel (id : Bool → Bool) D ⟨true, ht_CR⟩ ⟨false, hf_CR⟩ := by
    intro htf
    obtain ⟨n, c, _, hc0, hcn, _, hc⟩ :=
      isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp htf)
    have hall : ∀ i ≤ n, c i = true := by
      intro i
      induction i with
      | zero => intro _; exact hc0
      | succ i ih =>
        intro hi1
        have hstep := isUniformChain_iff.mp hc i (by omega)
        rw [id_eq, ih (by omega)] at hstep; simpa [D] using hstep
    have htf_eq : true = false := (hall n le_rfl).symm.trans hcn
    simp at htf_eq
  have hnsymm : ¬ Std.Symm (ChainRecurrentRel (id : Bool → Bool) D) :=
    fun hsymm ↦ hnottf (hsymm.symm _ _ hft)
  exact ⟨continuous_id, Function.surjective_id, hCR, hD, hnsymm,
    fun heq ↦ hnsymm ⟨fun _ _ h ↦ heq.symm h⟩⟩

end ChainReachabilityRelations

/-! ### 2. Repaired Equivalence, Clopenness, and Finiteness of Classes -/

section RepairedEquivalence

private lemma isClopen_of_equivalence_isOpen {α : Type*} [TopologicalSpace α]
    {r : α → α → Prop} (heq : Equivalence r) (hopen : ∀ x : α, IsOpen {y : α | r x y})
    (x : α) : IsClopen {y : α | r x y} := by
  refine ⟨isOpen_compl_iff.mp ?_, hopen x⟩
  rw [isOpen_iff_mem_nhds]
  exact fun z hz ↦ Filter.mem_of_superset ((hopen z).mem_nhds (heq.refl z)) fun _ hzw hxw ↦
    hz (heq.trans hxw (heq.symm hzw))

private lemma finite_classes_of_equivalence_isOpen {α : Type*} [TopologicalSpace α]
    [CompactSpace α] {r : α → α → Prop} (heq : Equivalence r)
    (hopen : ∀ x : α, IsOpen {y : α | r x y}) :
    (Set.range fun x : α ↦ {y : α | r x y}).Finite := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : α ↦ {y : α | r z y}) hopen
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, heq.refl z⟩
  refine (t.finite_toSet.image fun z : α ↦ {y : α | r z y}).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hzt, hzx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨z, hzt, Set.ext fun y ↦
    ⟨fun hzy ↦ heq.trans (heq.symm hzx) hzy, fun hxy ↦ heq.trans hzx hxy⟩⟩

private lemma symmetric_of_singleStep {X : Type*} [UniformSpace X] {f : X → X}
    {D : Set (X × X)}
    (hstep : ∀ u v : chainRecurrentSet f, (f u.1, v.1) ∈ D → ChainRecurrentRel f D v u) :
    Std.Symm (ChainRecurrentRel f D) := by
  have hlen : ∀ (n : ℕ) (c : ℕ → X) (hn : 0 < n) (hcCR : ∀ i ≤ n, c i ∈ chainRecurrentSet f),
      IsUniformChain f D n c →
      ChainRecurrentRel f D ⟨c n, hcCR n le_rfl⟩ ⟨c 0, hcCR 0 (Nat.zero_le n)⟩ := by
    intro n
    induction n with
    | zero => intro _ hn; exact (Nat.lt_irrefl 0 hn).elim
    | succ m ih =>
      intro c _ hcCR hc
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact hstep ⟨c 0, hcCR 0 (Nat.zero_le 1)⟩ ⟨c 1, hcCR 1 le_rfl⟩
          (isUniformChain_iff.mp hc 0 Nat.zero_lt_one)
      · exact (hstep ⟨c m, hcCR m (Nat.le_succ m)⟩ ⟨c (m + 1), hcCR (m + 1) le_rfl⟩
          (isUniformChain_iff.mp hc m (Nat.lt_succ_self m))).trans
          (ih c hm_pos (fun i hi ↦ hcCR i (Nat.le_succ_of_le hi))
            (isUniformChain_iff.mpr fun i hi ↦ isUniformChain_iff.mp hc i (Nat.lt_succ_of_lt hi)))
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨n, c, hn, hc0, hcn, hcCR, hc⟩ :=
    isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp hxy)
  have hx_eq : (⟨c 0, hcCR 0 (Nat.zero_le n)⟩ : chainRecurrentSet f) = x := Subtype.ext hc0
  have hy_eq : (⟨c n, hcCR n le_rfl⟩ : chainRecurrentSet f) = y := Subtype.ext hcn
  simpa only [hx_eq, hy_eq] using hlen n c hn hcCR hc

variable {X : Type*} [UniformSpace X] [CompactSpace X]

private lemma chainRecurrentRel_of_mem_comp {f : X → X} (hf : Continuous f)
    {D E₁ : Set (X × X)} (hE₁ : E₁ ∈ 𝓤 X) (hcomp : E₁ ○ E₁ ⊆ D)
    {a b : chainRecurrentSet f} (hab : (a.1, b.1) ∈ E₁) :
    ChainRecurrentRel f D a b := by
  obtain ⟨n, c, hn, hc0, hcn, hcCR, hc⟩ :=
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf a.2 hE₁)
  obtain ⟨d, hd0, hdn, hdCR, hd⟩ := chain_replace_right hE₁ hcomp hn hc0 hcn hcCR b.2 hc hab
  exact chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr ⟨n, d, hn, hd0, hdn, hdCR, hd⟩)

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every entourage
`D ∈ 𝓤 X`, and every `x : chainRecurrentSet f`, the forward internal chain-reachability set
`{y : chainRecurrentSet f | ChainRecurrentRel f D x y}` is open in `chainRecurrentSet f`. -/
theorem isOpen_chainRecurrentClass {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) (x : chainRecurrentSet f) :
    IsOpen {y : chainRecurrentSet f | ChainRecurrentRel f D x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hxy
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_symm_mem_uniformity_sets hD
  have hnhds : Subtype.val ⁻¹' SetRel.ball E₁ y.1 ∈ 𝓝 y :=
    continuous_subtype_val.tendsto y (SetRel.ball_mem_nhds y.1 hE₁)
  exact Filter.mem_of_superset hnhds fun w hyw ↦
    hxy.trans (chainRecurrentRel_of_mem_comp hf hE₁ hE₁_comp (SetRel.symm E₁ hyw))

private lemma compactSpace_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    CompactSpace (chainRecurrentSet f) :=
  isCompact_iff_compactSpace.mp (isClosed_chainRecurrentSet_of_compactSpace hf).isCompact

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every open symmetric
entourage `D ∈ 𝓤 X`, the internal chain-reachability relation `ChainRecurrentRel f D` on
`chainRecurrentSet f` is symmetric. -/
theorem symmetric_chainRecurrentRel_of_isOpen_isSymm {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_open : IsOpen D) (hD_symm : SetRel.IsSymm D) :
    Std.Symm (ChainRecurrentRel f D) := by
  classical
  refine symmetric_of_singleStep fun u v hfuv ↦ ?_
  have hmem_nhds : D ∈ 𝓝 (f u.1, v.1) := hD_open.mem_nhds hfuv
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hprod_sub⟩ := hmem_nhds
  obtain ⟨W₁, hW₁, hW₁_sub⟩ := UniformSpace.mem_nhds_iff.mp hU₁
  obtain ⟨W₂, hW₂, hW₂_sub⟩ := UniformSpace.mem_nhds_iff.mp hU₂
  let E : SetRel X X := SetRel.symmetrize ((W₁ ∩ W₂) ∩ D)
  have hE : E ∈ 𝓤 X := symmetrize_mem_uniformity (Filter.inter_mem (Filter.inter_mem hW₁ hW₂) hD)
  have hE_symm : E.IsSymm := inferInstance
  have hE_D : E ⊆ D := fun _ h ↦ (SetRel.symmetrize_subset_self h).2
  obtain ⟨n, c_u, hn, hcu0, hcun, hcuCR, hcu⟩ :=
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf u.2 hE)
  obtain ⟨m, c_v, hm, hcv0, hcvm, hcvCR, hcv⟩ :=
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf v.2 hE)
  have hbridge : (f (c_v (m - 1)), c_u 1) ∈ D := by
    have h1 : c_u 1 ∈ U₁ := by
      apply hW₁_sub
      have hstep0 := isUniformChain_iff.mp hcu 0 hn
      rw [hcu0] at hstep0
      exact (SetRel.symmetrize_subset_self (SetRel.symm E hstep0)).1.1
    have h2 : f (c_v (m - 1)) ∈ U₂ := by
      apply hW₂_sub
      have hstepm := isUniformChain_iff.mp hcv (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega, hcvm] at hstepm
      exact (SetRel.symmetrize_subset_self hstepm).1.2
    exact SetRel.symm D (hprod_sub ⟨h1, h2⟩)
  let L : ℕ := m + n - 1
  let w : ℕ → X := fun k ↦ if k < m then c_v k else c_u (k - m + 1)
  have hw0 : w 0 = v.1 := by simp only [w, hm, ↓reduceIte, hcv0]
  have hwL : w L = u.1 := by
    have hnot : ¬ (L < m) := by dsimp [L]; omega
    simp only [w, hnot, ↓reduceIte, show L - m + 1 = n by dsimp [L]; omega, hcun]
  refine chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
    ⟨L, w, by dsimp [L]; omega, hw0, hwL, fun k hk ↦ ?_, isUniformChain_iff.mpr fun k hk ↦ ?_⟩)
  · by_cases hkm : k < m <;> simp only [w, hkm, ↓reduceIte]
    exacts [hcvCR k (Nat.le_of_lt hkm), hcuCR (k - m + 1) (by dsimp [L] at hk; omega)]
  · by_cases hk1 : k + 1 < m
    · have hkm : k < m := by omega
      simp only [w, hkm, hk1, ↓reduceIte]
      exact hE_D (isUniformChain_iff.mp hcv k hkm)
    · by_cases hkeq : k + 1 = m
      · have hkm : k < m := by omega
        have hwk : w k = c_v (m - 1) := by
          simp only [w, hkm, ↓reduceIte]; rw [show k = m - 1 by omega]
        have hwk1 : w (k + 1) = c_u 1 := by
          simp only [w, hk1, ↓reduceIte, show k + 1 - m + 1 = 1 by omega]
        rw [hwk, hwk1]; exact hbridge
      · have hnot0 : ¬ (k < m) := by omega
        simp only [w, hnot0, hk1, ↓reduceIte, show k + 1 - m + 1 = (k - m + 1) + 1 by omega]
        exact hE_D (isUniformChain_iff.mp hcu (k - m + 1) (by dsimp [L] at hk; omega))

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every open symmetric
entourage `D ∈ 𝓤 X`, `ChainRecurrentRel f D` is an equivalence relation on
`chainRecurrentSet f`. -/
theorem equivalence_chainRecurrentRel_of_isOpen_isSymm {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_open : IsOpen D) (hD_symm : SetRel.IsSymm D) :
    Equivalence (ChainRecurrentRel f D) :=
  ⟨ChainRecurrentRel.refl hf hD,
    fun h ↦ (symmetric_chainRecurrentRel_of_isOpen_isSymm hf hD hD_open hD_symm).symm _ _ h,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every open symmetric
entourage `D ∈ 𝓤 X`, and every `x : chainRecurrentSet f`, the equivalence class
`{y : chainRecurrentSet f | ChainRecurrentRel f D x y}` is clopen in `chainRecurrentSet f`. -/
theorem isClopen_chainRecurrentClass_of_isOpen_isSymm {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_open : IsOpen D) (hD_symm : SetRel.IsSymm D)
    (x : chainRecurrentSet f) :
    IsClopen {y : chainRecurrentSet f | ChainRecurrentRel f D x y} :=
  isClopen_of_equivalence_isOpen
    (equivalence_chainRecurrentRel_of_isOpen_isSymm hf hD hD_open hD_symm)
    (isOpen_chainRecurrentClass hf hD) x

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every open symmetric
entourage `D ∈ 𝓤 X`, there are only finitely many `ChainRecurrentRel f D`-equivalence classes in
`chainRecurrentSet f`. -/
theorem finite_chainRecurrentClasses_of_isOpen_isSymm {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_open : IsOpen D) (hD_symm : SetRel.IsSymm D) :
    (Set.range fun x : chainRecurrentSet f ↦
      {y : chainRecurrentSet f | ChainRecurrentRel f D x y}).Finite := by
  let _ : CompactSpace (chainRecurrentSet f) := compactSpace_chainRecurrentSet hf
  exact finite_classes_of_equivalence_isOpen
    (equivalence_chainRecurrentRel_of_isOpen_isSymm hf hD hD_open hD_symm)
    (isOpen_chainRecurrentClass hf hD)

private lemma chainRecurrentRel_map_self {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) (u : chainRecurrentSet f) :
    ChainRecurrentRel f D ⟨f u.1, mapsTo_chainRecurrentSet_of_compactSpace hf u.2⟩ u := by
  obtain ⟨E₁, hE₁, _, hE₁_comp⟩ := comp_symm_mem_uniformity_sets hD
  have hE₁_sub : E₁ ⊆ D := subset_of_comp_subset hE₁ hE₁_comp
  obtain ⟨n, c, hn, hc0, hcn, hcCR, hc⟩ :=
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf u.2 hE₁)
  have hstep0 : ChainRecurrentRel f D ⟨f u.1, mapsTo_chainRecurrentSet_of_compactSpace hf u.2⟩
      ⟨c 1, hcCR 1 hn⟩ := by
    have h01 : (f u.1, c 1) ∈ E₁ := by simpa only [hc0] using isUniformChain_iff.mp hc 0 hn
    exact chainRecurrentRel_of_mem_comp hf hE₁ hE₁_comp h01
  by_cases hn1 : n = 1
  · subst hn1
    have hc1_eq : (⟨c 1, hcCR 1 le_rfl⟩ : chainRecurrentSet f) = u := Subtype.ext hcn
    simpa only [hc1_eq] using hstep0
  · refine hstep0.trans (chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
      ⟨n - 1, fun j ↦ c (j + 1), by omega, rfl, by simpa [show n - 1 + 1 = n by omega] using hcn,
        fun j hj ↦ hcCR (j + 1) (by omega),
        isUniformChain_iff.mpr fun j hj ↦
          hE₁_sub (isUniformChain_iff.mp hc (j + 1) (by omega))⟩))

/-- On a compact Hausdorff uniform space, for every continuous self-map `f : X → X` and every
symmetric entourage `D ∈ 𝓤 X` (without requiring `D` to be open), the internal chain-reachability
relation `ChainRecurrentRel f D` on `chainRecurrentSet f` is symmetric. -/
theorem symmetric_chainRecurrentRel_of_t2Space_isSymm [T2Space X] {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_symm : SetRel.IsSymm D) :
    Std.Symm (ChainRecurrentRel f D) := by
  classical
  refine symmetric_of_singleStep fun u v hfuv ↦ ?_
  let I := {E : Set (X × X) // E ∈ 𝓤 X}
  choose m_E c_E hm_pos hc0 hcm hcCR hc_chain using fun E : I ↦
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf v.2 E.2)
  let p : I → X := fun E ↦ c_E E (m_E E - 1)
  have hp_CR : ∀ E : I, p E ∈ chainRecurrentSet f :=
    fun E ↦ hcCR E (m_E E - 1) (Nat.sub_le _ 1)
  obtain ⟨𝒰, h𝒰_sub⟩ := exists_ultrafilter_uniformity X
  obtain ⟨w, _, hw_lim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map p) (by simp)
  have h_tendsto : Tendsto p (𝒰 : Filter I) (𝓝 w) := hw_lim
  have hw_CR : w ∈ chainRecurrentSet f :=
    (isClosed_chainRecurrentSet_of_compactSpace hf).mem_of_tendsto h_tendsto
      (Filter.Eventually.of_forall hp_CR)
  have hfw_lim2 : Tendsto (f ∘ p) (𝒰 : Filter I) (𝓝 v.1) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨V, hV, hV_sub⟩ := UniformSpace.mem_nhds_iff.mp hU
    refine Filter.mem_of_superset (h𝒰_sub V hV) fun E hEV ↦ hV_sub ?_
    have hstep_m := isUniformChain_iff.mp (hc_chain E) (m_E E - 1) (by have := hm_pos E; omega)
    rw [show m_E E - 1 + 1 = m_E E by have := hm_pos E; omega, hcm E] at hstep_m
    exact hEV hstep_m
  have hfw_eq : f w = v.1 := tendsto_nhds_unique ((hf.tendsto w).comp h_tendsto) hfw_lim2
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_symm_mem_uniformity_sets hD
  obtain ⟨E, hwpE, hED⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (h_tendsto.eventually (SetRel.ball_mem_nhds w hE₁)) (h𝒰_sub D hD))
  have hvw : ChainRecurrentRel f D v ⟨w, hw_CR⟩ := by
    have hpEw : ChainRecurrentRel f D ⟨p E, hp_CR E⟩ ⟨w, hw_CR⟩ :=
      chainRecurrentRel_of_mem_comp hf hE₁ hE₁_comp hwpE
    have hvpE : ChainRecurrentRel f D v ⟨p E, hp_CR E⟩ := by
      by_cases hm1 : m_E E = 1
      · have hp_eq : (⟨p E, hp_CR E⟩ : chainRecurrentSet f) = v := by ext; simp [p, hm1, hc0 E]
        rw [hp_eq]; exact ChainRecurrentRel.refl hf hD v
      · exact chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
          ⟨m_E E - 1, c_E E, by have := hm_pos E; omega, hc0 E, rfl,
            fun i hi ↦ hcCR E i (by omega),
            isUniformChain_iff.mpr fun i hi ↦
              hED (isUniformChain_iff.mp (hc_chain E) i (by omega))⟩)
    exact hvpE.trans hpEw
  let fu_pt : chainRecurrentSet f := ⟨f u.1, mapsTo_chainRecurrentSet_of_compactSpace hf u.2⟩
  have hwfu : ChainRecurrentRel f D ⟨w, hw_CR⟩ fu_pt := by
    let c1 : ℕ → X := fun i ↦ if i = 0 then w else f u.1
    refine chainRecurrentRel_iff.mpr (isUniformChainInFromTo_iff.mpr
      ⟨1, c1, Nat.zero_lt_one, rfl, rfl, fun i _ ↦ ?_, isUniformChain_iff.mpr fun i hi ↦ ?_⟩)
    · by_cases hi0 : i = 0 <;> simp only [c1, hi0, ↓reduceIte]
      exacts [hw_CR, fu_pt.2]
    · rw [show i = 0 by omega]
      simpa only [c1, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hfw_eq] using
        SetRel.symm D hfuv
  exact (hvw.trans hwfu).trans (chainRecurrentRel_map_self hf hD u)

/-- On a compact Hausdorff uniform space, for every continuous self-map `f : X → X` and every
symmetric entourage `D ∈ 𝓤 X`, `ChainRecurrentRel f D` is an equivalence relation on
`chainRecurrentSet f`. -/
theorem equivalence_chainRecurrentRel_of_t2Space_isSymm [T2Space X] {f : X → X}
    (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_symm : SetRel.IsSymm D) :
    Equivalence (ChainRecurrentRel f D) :=
  ⟨ChainRecurrentRel.refl hf hD,
    fun h ↦ (symmetric_chainRecurrentRel_of_t2Space_isSymm hf hD hD_symm).symm _ _ h,
    fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- On a compact Hausdorff uniform space, for every continuous self-map `f : X → X`, every symmetric
entourage `D ∈ 𝓤 X`, and every `x : chainRecurrentSet f`, the equivalence class
`{y : chainRecurrentSet f | ChainRecurrentRel f D x y}` is clopen in `chainRecurrentSet f`. -/
theorem isClopen_chainRecurrentClass_of_t2Space_isSymm [T2Space X] {f : X → X}
    (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_symm : SetRel.IsSymm D)
    (x : chainRecurrentSet f) :
    IsClopen {y : chainRecurrentSet f | ChainRecurrentRel f D x y} :=
  isClopen_of_equivalence_isOpen
    (equivalence_chainRecurrentRel_of_t2Space_isSymm hf hD hD_symm)
    (isOpen_chainRecurrentClass hf hD) x

/-- On a compact Hausdorff uniform space, for every continuous self-map `f : X → X` and every
symmetric entourage `D ∈ 𝓤 X`, there are only finitely many `ChainRecurrentRel f D` equivalence
classes in `chainRecurrentSet f`. -/
theorem finite_chainRecurrentClasses_of_t2Space_isSymm [T2Space X] {f : X → X}
    (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_symm : SetRel.IsSymm D) :
    (Set.range fun x : chainRecurrentSet f ↦
      {y : chainRecurrentSet f | ChainRecurrentRel f D x y}).Finite := by
  let _ : CompactSpace (chainRecurrentSet f) := compactSpace_chainRecurrentSet hf
  exact finite_classes_of_equivalence_isOpen
    (equivalence_chainRecurrentRel_of_t2Space_isSymm hf hD hD_symm)
    (isOpen_chainRecurrentClass hf hD)

end RepairedEquivalence

/-! ### 3. Mutual Chain-Reachability Components and Closed-Chain Period GCD -/

section MutualComponentsAndGCD

variable {X : Type*} [UniformSpace X]

/-- Mutual internal chain-reachability relation on `chainRecurrentSet f`: `x` and `y` mutually
reach one another via positive-length `D`-chains contained in `chainRecurrentSet f`. -/
def MutualChainRecurrentRel (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) : Prop :=
  ChainRecurrentRel f D x y ∧ ChainRecurrentRel f D y x

lemma mutualChainRecurrentRel_def (f : X → X) (D : Set (X × X)) (x y : chainRecurrentSet f) :
    MutualChainRecurrentRel f D x y = (ChainRecurrentRel f D x y ∧ ChainRecurrentRel f D y x) :=
  rfl

@[simp, grind =]
lemma mutualChainRecurrentRel_iff {f : X → X} {D : Set (X × X)} {x y : chainRecurrentSet f} :
    MutualChainRecurrentRel f D x y ↔ ChainRecurrentRel f D x y ∧ ChainRecurrentRel f D y x :=
  Iff.rfl

/-- Symmetry of `MutualChainRecurrentRel`. -/
theorem MutualChainRecurrentRel.symm {f : X → X} {D : Set (X × X)} {x y : chainRecurrentSet f}
    (h : MutualChainRecurrentRel f D x y) : MutualChainRecurrentRel f D y x := ⟨h.2, h.1⟩

/-- Transitivity of `MutualChainRecurrentRel`. -/
theorem MutualChainRecurrentRel.trans {f : X → X} {D : Set (X × X)} {x y z : chainRecurrentSet f}
    (hxy : MutualChainRecurrentRel f D x y) (hyz : MutualChainRecurrentRel f D y z) :
    MutualChainRecurrentRel f D x z := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- Monotonicity of `MutualChainRecurrentRel` in the relation `D`. -/
theorem MutualChainRecurrentRel.mono {f : X → X} {D₁ D₂ : Set (X × X)} {x y : chainRecurrentSet f}
    (h : MutualChainRecurrentRel f D₁ x y) (hD : D₁ ⊆ D₂) : MutualChainRecurrentRel f D₂ x y :=
  ⟨h.1.mono hD, h.2.mono hD⟩

/-- Whenever `ChainRecurrentRel f D` is symmetric, `MutualChainRecurrentRel f D` coincides
identically with `ChainRecurrentRel f D`. -/
theorem mutualChainRecurrentRel_eq_chainRecurrentRel_of_symmetric {f : X → X} {D : Set (X × X)}
    (hsymm : Std.Symm (ChainRecurrentRel f D)) :
    MutualChainRecurrentRel f D = ChainRecurrentRel f D := by
  ext x y; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsymm.symm _ _ h⟩⟩

section CompactMutual

variable [CompactSpace X]

/-- Reflexivity of `MutualChainRecurrentRel` on a compact uniform space for any continuous self-map
`f : X → X` and any entourage `D ∈ 𝓤 X`. -/
theorem MutualChainRecurrentRel.refl {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) (x : chainRecurrentSet f) : MutualChainRecurrentRel f D x x :=
  ⟨ChainRecurrentRel.refl hf hD x, ChainRecurrentRel.refl hf hD x⟩

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every arbitrary
entourage `D ∈ 𝓤 X` (without requiring `D` to be open or symmetric, or `X` to be Hausdorff),
`MutualChainRecurrentRel f D` is an equivalence relation on `chainRecurrentSet f`. -/
theorem equivalence_mutualChainRecurrentRel {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) : Equivalence (MutualChainRecurrentRel f D) :=
  ⟨MutualChainRecurrentRel.refl hf hD, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every entourage
`D ∈ 𝓤 X`, every open symmetric entourage `D₀ ∈ 𝓤 X` with `D₀ ⊆ D`, and every
`z : chainRecurrentSet f`, the mutual class `{y | MutualChainRecurrentRel f D z y}` equals the
union of the `ChainRecurrentRel f D₀`-classes of its members. -/
theorem mutualChainRecurrentClass_eq_biUnion_chainRecurrentClass {f : X → X} (hf : Continuous f)
    {D D₀ : Set (X × X)} (hD₀ : D₀ ∈ 𝓤 X) (hD₀_open : IsOpen D₀)
    (hD₀_symm : SetRel.IsSymm D₀) (hD₀_sub : D₀ ⊆ D) (z : chainRecurrentSet f) :
    {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y} =
      ⋃ x ∈ {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y},
        {y : chainRecurrentSet f | ChainRecurrentRel f D₀ x y} := by
  have hsymm₀ := symmetric_chainRecurrentRel_of_isOpen_isSymm hf hD₀ hD₀_open hD₀_symm
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  refine ⟨fun hzy ↦ ⟨y, hzy, ChainRecurrentRel.refl hf hD₀ y⟩, ?_⟩
  rintro ⟨x, hzx, hxy₀⟩
  exact hzx.trans ⟨hxy₀.mono hD₀_sub, (hsymm₀.symm _ _ hxy₀).mono hD₀_sub⟩

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every arbitrary entourage
`D ∈ 𝓤 X`, and every `z : chainRecurrentSet f`, the mutual chain-reachability component
`{y : chainRecurrentSet f | MutualChainRecurrentRel f D z y}` is open in `chainRecurrentSet f`. -/
theorem isOpen_mutualChainRecurrentClass {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) (z : chainRecurrentSet f) :
    IsOpen {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y} := by
  obtain ⟨D₀, hD₀, hD₀_open, hD₀_symm, hD₀_sub⟩ := exists_isOpen_isSymm_mem_uniformity_subset hD
  rw [mutualChainRecurrentClass_eq_biUnion_chainRecurrentClass hf hD₀ hD₀_open hD₀_symm hD₀_sub z]
  exact isOpen_biUnion fun x _ ↦ isOpen_chainRecurrentClass hf hD₀ x

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every arbitrary entourage
`D ∈ 𝓤 X`, and every `z : chainRecurrentSet f`, the mutual chain-reachability component
`{y : chainRecurrentSet f | MutualChainRecurrentRel f D z y}` is clopen in `chainRecurrentSet f`.
-/
theorem isClopen_mutualChainRecurrentClass {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) (z : chainRecurrentSet f) :
    IsClopen {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y} :=
  isClopen_of_equivalence_isOpen (equivalence_mutualChainRecurrentRel hf hD)
    (isOpen_mutualChainRecurrentClass hf hD) z

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every arbitrary
entourage `D ∈ 𝓤 X`, there are only finitely many `MutualChainRecurrentRel f D` equivalence
classes in `chainRecurrentSet f`. -/
theorem finite_mutualChainRecurrentClasses {f : X → X} (hf : Continuous f) {D : Set (X × X)}
    (hD : D ∈ 𝓤 X) :
    (Set.range fun z : chainRecurrentSet f ↦
      {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y}).Finite := by
  let _ : CompactSpace (chainRecurrentSet f) := compactSpace_chainRecurrentSet hf
  exact finite_classes_of_equivalence_isOpen (equivalence_mutualChainRecurrentRel hf hD)
    (isOpen_mutualChainRecurrentClass hf hD)

/-- Uniform bidirectional chain-length bound on each mutual component: on a compact uniform space,
for every continuous self-map `f : X → X`, every entourage `D ∈ 𝓤 X`, and every
`z : chainRecurrentSet f`, there exists `B ≥ 1` such that every `x` in the mutual component
`{y | MutualChainRecurrentRel f D z y}` is joined to `z` and from `z` by `D`-chains in
`chainRecurrentSet f` of positive lengths at most `B`. -/
theorem exists_uniform_bound_mutualChainRecurrentClass {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) (z : chainRecurrentSet f) :
    ∃ B ≥ 1, ∀ x ∈ {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y},
      (∃ (n₁ : ℕ) (c₁ : ℕ → X), 1 ≤ n₁ ∧ n₁ ≤ B ∧ c₁ 0 = x.1 ∧ c₁ n₁ = z.1 ∧
        (∀ i ≤ n₁, c₁ i ∈ chainRecurrentSet f) ∧ IsUniformChain f D n₁ c₁) ∧
      (∃ (n₂ : ℕ) (c₂ : ℕ → X), 1 ≤ n₂ ∧ n₂ ≤ B ∧ c₂ 0 = z.1 ∧ c₂ n₂ = x.1 ∧
        (∀ i ≤ n₂, c₂ i ∈ chainRecurrentSet f) ∧ IsUniformChain f D n₂ c₂) := by
  classical
  let _ : CompactSpace (chainRecurrentSet f) := compactSpace_chainRecurrentSet hf
  let A : Set (chainRecurrentSet f) := {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y}
  have hA_compact : IsCompact A := (isClopen_mutualChainRecurrentClass hf hD z).isClosed.isCompact
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_symm_mem_uniformity_sets hD
  have hE₁_sub : E₁ ⊆ D := subset_of_comp_subset hE₁ hE₁_comp
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  let E₂ : SetRel X X := E₁ ∩ (Prod.map f f ⁻¹' E₁)
  have hE₂ : E₂ ∈ 𝓤 X := Filter.inter_mem hE₁ (huc hE₁)
  have hE₂_symm : E₂.IsSymm := inferInstance
  choose m_a c_a hm_pos hca0 hcam hcaCR hca using fun a : chainRecurrentSet f ↦
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf a.2 hE₁)
  let U : chainRecurrentSet f → Set (chainRecurrentSet f) :=
    fun a ↦ Subtype.val ⁻¹' interior (SetRel.ball E₂ a.1)
  have hA_cov : A ⊆ ⋃ a ∈ A, U a := fun a ha ↦ Set.mem_iUnion₂.mpr
    ⟨a, ha, mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds a.1 hE₂)⟩
  obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ := hA_compact.elim_finite_subcover_image
    (fun _ _ ↦ isOpen_interior.preimage continuous_subtype_val) hA_cov
  let t : Finset (chainRecurrentSet f) := ht_fin.toFinset
  have hpath_az : ∀ a : chainRecurrentSet f, ∃ (p_len : ℕ) (c_az : ℕ → X),
      a ∈ A → 0 < p_len ∧ c_az 0 = a.1 ∧ c_az p_len = z.1 ∧
        (∀ i ≤ p_len, c_az i ∈ chainRecurrentSet f) ∧ IsUniformChain f D p_len c_az := fun a ↦ by
    by_cases ha : a ∈ A
    · obtain ⟨p_len, c_az, hp, h0, hpz, hCR, hch⟩ :=
        isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp ha.2)
      exact ⟨p_len, c_az, fun _ ↦ ⟨hp, h0, hpz, hCR, hch⟩⟩
    · exact ⟨1, fun _ ↦ z.1, fun h ↦ (ha h).elim⟩
  have hpath_za : ∀ a : chainRecurrentSet f, ∃ (q_len : ℕ) (c_za : ℕ → X),
      a ∈ A → 0 < q_len ∧ c_za 0 = z.1 ∧ c_za q_len = a.1 ∧
        (∀ i ≤ q_len, c_za i ∈ chainRecurrentSet f) ∧ IsUniformChain f D q_len c_za := fun a ↦ by
    by_cases ha : a ∈ A
    · obtain ⟨q_len, c_za, hq, h0, hqa, hCR, hch⟩ :=
        isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp ha.1)
      exact ⟨q_len, c_za, fun _ ↦ ⟨hq, h0, hqa, hCR, hch⟩⟩
    · exact ⟨1, fun _ ↦ z.1, fun h ↦ (ha h).elim⟩
  choose p_len c_az hp_az using hpath_az
  choose q_len c_za hq_za using hpath_za
  let B : ℕ := max 1 (t.sup fun a ↦ m_a a + max (p_len a) (q_len a))
  refine ⟨B, le_max_left _ _, fun x hxA ↦ ?_⟩
  obtain ⟨a, hat_set, hxa_mem⟩ := Set.mem_iUnion₂.mp (ht_cov hxA)
  have hat : a ∈ t := ht_fin.mem_toFinset.mpr hat_set
  have hxa_E₂ : (x.1, a.1) ∈ E₂ :=
    SetRel.mem_ball.mp (interior_subset (Set.mem_preimage.mp hxa_mem))
  have hax_E₂ : (a.1, x.1) ∈ E₂ := SetRel.symm E₂ hxa_E₂
  have hbound : m_a a + max (p_len a) (q_len a) ≤ B :=
    (Finset.le_sup (f := fun b ↦ m_a b + max (p_len b) (q_len b)) hat).trans (le_max_right _ _)
  obtain ⟨hp_pos, haz0, hazp, hazCR, haz_ch⟩ := hp_az a (ht_sub hat_set)
  obtain ⟨hq_pos, hza0, hzaq, hzaCR, hza_ch⟩ := hq_za a (ht_sub hat_set)
  constructor
  · let d₁ : ℕ → X := fun i ↦ if i = 0 then x.1 else c_a a i
    have hd₁_m : d₁ (m_a a) = a.1 := by simp only [d₁, (hm_pos a).ne', ↓reduceIte, hcam a]
    have hd₁_CR : ∀ i ≤ m_a a, d₁ i ∈ chainRecurrentSet f := fun i hi ↦ by
      by_cases hi0 : i = 0 <;> simp only [d₁, hi0, ↓reduceIte]
      exacts [x.2, hcaCR a i hi]
    have hd₁_ch : IsUniformChain f D (m_a a) d₁ := isUniformChain_iff.mpr fun i hi ↦ by
      by_cases hi0 : i = 0
      · subst hi0
        have h2 : (f a.1, c_a a 1) ∈ E₁ := by
          simpa only [hca0 a] using isUniformChain_iff.mp (hca a) 0 (hm_pos a)
        simpa only [d₁, ↓reduceIte, zero_add, one_ne_zero] using
          hE₁_comp (SetRel.prodMk_mem_comp hxa_E₂.2 h2)
      · have hi1 : i + 1 ≠ 0 := by omega
        simp only [d₁, hi0, hi1, ↓reduceIte]
        exact hE₁_sub (isUniformChain_iff.mp (hca a) i hi)
    have hjoin₁ : d₁ (m_a a) = c_az a 0 := hd₁_m.trans haz0.symm
    exact ⟨m_a a + p_len a, chainAppend (m_a a) d₁ (c_az a), by have := hm_pos a; omega, by omega,
      by rw [chainAppend_of_lt (hm_pos a)]; simp only [d₁, ↓reduceIte],
      by rw [chainAppend_add, hazp],
      chainAppend_mem_of_le hjoin₁ hd₁_CR hazCR, hd₁_ch.append haz_ch hjoin₁⟩
  · obtain ⟨d₂, hd₂_0, hd₂_m, hd₂_CR, hd₂_ch⟩ :=
      chain_replace_right hE₁ hE₁_comp (hm_pos a) (hca0 a) (hcam a) (hcaCR a) x.2 (hca a) hax_E₂.1
    have hjoin₂ : c_za a (q_len a) = d₂ 0 := hzaq.trans hd₂_0.symm
    exact ⟨q_len a + m_a a, chainAppend (q_len a) (c_za a) d₂, by omega, by omega,
      by rw [chainAppend_of_lt hq_pos, hza0], by rw [chainAppend_add, hd₂_m],
      chainAppend_mem_of_le hjoin₂ hzaCR hd₂_CR, hza_ch.append hd₂_ch hjoin₂⟩

end CompactMutual

/-! ### 4. Closed-Chain Lengths and Invariance of Positive Period GCD -/

/-- Set of positive lengths of closed `D`-chains from `x` to `x` whose vertices all lie in
`chainRecurrentSet f`. -/
def closedChainLengthsInCR (f : X → X) (D : Set (X × X)) (x : X) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ c : ℕ → X, c 0 = x ∧ c n = x ∧
    (∀ i ≤ n, c i ∈ chainRecurrentSet f) ∧ IsUniformChain f D n c}

lemma closedChainLengthsInCR_def (f : X → X) (D : Set (X × X)) (x : X) :
    closedChainLengthsInCR f D x =
      {n : ℕ | 0 < n ∧ ∃ c : ℕ → X, c 0 = x ∧ c n = x ∧
        (∀ i ≤ n, c i ∈ chainRecurrentSet f) ∧ IsUniformChain f D n c} := rfl

@[simp, grind =]
lemma mem_closedChainLengthsInCR_iff {f : X → X} {D : Set (X × X)} {x : X} {n : ℕ} :
    n ∈ closedChainLengthsInCR f D x ↔
      0 < n ∧ ∃ c : ℕ → X, c 0 = x ∧ c n = x ∧
        (∀ i ≤ n, c i ∈ chainRecurrentSet f) ∧ IsUniformChain f D n c := Iff.rfl

/-- Additive closure of `closedChainLengthsInCR f D x`: concatenating closed `D`-chains in
`chainRecurrentSet f` of lengths `m` and `n` yields a closed `D`-chain of length `m + n`. -/
theorem add_mem_closedChainLengthsInCR {f : X → X} {D : Set (X × X)} {x : X} {m n : ℕ}
    (hm : m ∈ closedChainLengthsInCR f D x) (hn : n ∈ closedChainLengthsInCR f D x) :
    m + n ∈ closedChainLengthsInCR f D x := by
  obtain ⟨hm_pos, c₁, hc₁0, hc₁m, hc₁CR, hc₁⟩ := mem_closedChainLengthsInCR_iff.mp hm
  obtain ⟨_, c₂, hc₂0, hc₂n, hc₂CR, hc₂⟩ := mem_closedChainLengthsInCR_iff.mp hn
  have hjoin : c₁ m = c₂ 0 := hc₁m.trans hc₂0.symm
  exact mem_closedChainLengthsInCR_iff.mpr ⟨Nat.add_pos_left hm_pos n, chainAppend m c₁ c₂,
    by rw [chainAppend_of_lt hm_pos, hc₁0], by rw [chainAppend_add, hc₂n],
    chainAppend_mem_of_le hjoin hc₁CR hc₂CR, hc₁.append hc₂ hjoin⟩

/-- On a compact uniform space, for every continuous self-map `f : X → X`, every entourage
`D ∈ 𝓤 X`, and every `x ∈ chainRecurrentSet f`, `closedChainLengthsInCR f D x` contains a positive
integer. -/
theorem exists_pos_mem_closedChainLengthsInCR [CompactSpace X] {f : X → X} (hf : Continuous f)
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) {x : X} (hx : x ∈ chainRecurrentSet f) :
    ∃ n ∈ closedChainLengthsInCR f D x, 0 < n := by
  obtain ⟨n, c, hn, hc0, hcn, hcCR, hc⟩ :=
    isUniformChainInFromTo_iff.mp (exists_closedChain_in_chainRecurrentSet hf hx hD)
  exact ⟨n, mem_closedChainLengthsInCR_iff.mpr ⟨hn, c, hc0, hcn, hcCR, hc⟩, hn⟩

private lemma forall_dvd_closedChainLengthsInCR_of_mutual {f : X → X} {D : Set (X × X)}
    {z x : chainRecurrentSet f} (hzx : MutualChainRecurrentRel f D z x) {d : ℕ}
    (hd : ∀ n ∈ closedChainLengthsInCR f D z.1, d ∣ n) :
    ∀ m ∈ closedChainLengthsInCR f D x.1, d ∣ m := by
  intro m hm
  obtain ⟨p, c₁, hp, hc₁0, hc₁p, hc₁CR, hc₁⟩ :=
    isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp hzx.1)
  obtain ⟨q, c₂, _, hc₂0, hc₂q, hc₂CR, hc₂⟩ :=
    isUniformChainInFromTo_iff.mp (chainRecurrentRel_iff.mp hzx.2)
  obtain ⟨_, c_m, hcm0, hcmm, hcmCR, hcm⟩ := mem_closedChainLengthsInCR_iff.mp hm
  have hpq_mem : p + q ∈ closedChainLengthsInCR f D z.1 := by
    have hjoin : c₁ p = c₂ 0 := hc₁p.trans hc₂0.symm
    exact mem_closedChainLengthsInCR_iff.mpr ⟨Nat.add_pos_left hp q, chainAppend p c₁ c₂,
      by rw [chainAppend_of_lt hp, hc₁0], by rw [chainAppend_add, hc₂q],
      chainAppend_mem_of_le hjoin hc₁CR hc₂CR, hc₁.append hc₂ hjoin⟩
  have hpmq_mem : p + (m + q) ∈ closedChainLengthsInCR f D z.1 := by
    have hjoin_m2 : c_m m = c₂ 0 := hcmm.trans hc₂0.symm
    have hjoin_1m : c₁ p = chainAppend m c_m c₂ 0 := by
      rw [chainAppend_of_lt (mem_closedChainLengthsInCR_iff.mp hm).1, hc₁p, hcm0]
    exact mem_closedChainLengthsInCR_iff.mpr
      ⟨Nat.add_pos_left hp _, chainAppend p c₁ (chainAppend m c_m c₂),
        by rw [chainAppend_of_lt hp, hc₁0], by rw [chainAppend_add, chainAppend_add, hc₂q],
        chainAppend_mem_of_le hjoin_1m hc₁CR (chainAppend_mem_of_le hjoin_m2 hcmCR hc₂CR),
        hc₁.append (hcm.append hc₂ hjoin_m2) hjoin_1m⟩
  have hd_pmq : d ∣ (p + q) + m := by
    simpa only [show p + (m + q) = (p + q) + m by omega] using hd (p + (m + q)) hpmq_mem
  exact (Nat.dvd_add_right (hd (p + q) hpq_mem)).mp hd_pmq

/-- Invariance of the positive greatest common divisor of closed-chain lengths across each mutual
component for an arbitrary entourage `D ∈ 𝓤 X`: on a compact uniform space, for every continuous
self-map `f : X → X`, every entourage `D ∈ 𝓤 X`, and every `z : chainRecurrentSet f`, there exists
`k ≥ 1` such that for every `x` in `{y | MutualChainRecurrentRel f D z y}`, `k` is the positive
greatest common divisor of `closedChainLengthsInCR f D x.1`. -/
theorem exists_pos_gcd_closedChainLengthsInCR_on_mutualClass [CompactSpace X] {f : X → X}
    (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X) (z : chainRecurrentSet f) :
    ∃ k ≥ 1, ∀ x ∈ {y : chainRecurrentSet f | MutualChainRecurrentRel f D z y},
      ∀ d : ℕ, d ∣ k ↔ ∀ n ∈ closedChainLengthsInCR f D x.1, d ∣ n := by
  obtain ⟨k, ⟨hk_pos, hk_z⟩, _⟩ :=
    existsUnique_pos_gcd_of_subset (exists_pos_mem_closedChainLengthsInCR hf hD z.2)
  exact ⟨k, hk_pos, fun x hzx d ↦ (hk_z d).trans
    ⟨forall_dvd_closedChainLengthsInCR_of_mutual hzx,
      forall_dvd_closedChainLengthsInCR_of_mutual hzx.symm⟩⟩

/-- Invariance of the positive greatest common divisor of closed-chain lengths across an open
symmetric `ChainRecurrentRel f D`-equivalence class on any compact uniform space. -/
theorem exists_pos_gcd_closedChainLengthsInCR_on_class_of_isOpen_isSymm [CompactSpace X]
    {f : X → X} (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X) (hD_open : IsOpen D)
    (hD_symm : SetRel.IsSymm D) (z : chainRecurrentSet f) :
    ∃ k ≥ 1, ∀ x ∈ {y : chainRecurrentSet f | ChainRecurrentRel f D z y},
      ∀ d : ℕ, d ∣ k ↔ ∀ n ∈ closedChainLengthsInCR f D x.1, d ∣ n := by
  have heq := mutualChainRecurrentRel_eq_chainRecurrentRel_of_symmetric
    (symmetric_chainRecurrentRel_of_isOpen_isSymm hf hD hD_open hD_symm)
  simpa only [← heq] using exists_pos_gcd_closedChainLengthsInCR_on_mutualClass hf hD z

/-- Invariance of the positive greatest common divisor of closed-chain lengths across a symmetric
`ChainRecurrentRel f D`-equivalence class on any compact Hausdorff uniform space. -/
theorem exists_pos_gcd_closedChainLengthsInCR_on_class_of_t2Space_isSymm [CompactSpace X]
    [T2Space X] {f : X → X} (hf : Continuous f) {D : Set (X × X)} (hD : D ∈ 𝓤 X)
    (hD_symm : SetRel.IsSymm D) (z : chainRecurrentSet f) :
    ∃ k ≥ 1, ∀ x ∈ {y : chainRecurrentSet f | ChainRecurrentRel f D z y},
      ∀ d : ℕ, d ∣ k ↔ ∀ n ∈ closedChainLengthsInCR f D x.1, d ∣ n := by
  have heq := mutualChainRecurrentRel_eq_chainRecurrentRel_of_symmetric
    (symmetric_chainRecurrentRel_of_t2Space_isSymm hf hD hD_symm)
  simpa only [← heq] using exists_pos_gcd_closedChainLengthsInCR_on_mutualClass hf hD z

end MutualComponentsAndGCD

end

end Papers.arxiv_2507_03982
