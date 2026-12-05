module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2510_17255.Defs

/-!
# Basic Properties of Expansive Observables, Equicontinuity, and Observable Stable Sets

Elementary algebraic, topological, and dynamical properties of strongly expansive observables,
constant observables, expansive observables, subspace local constancy, two-sided equicontinuity,
pointwise expansivity, pseudoexpansivity, and observable stable/unstable sets from S. Bautista,
W. Jung, and C. A. Morales, *Characterizing expansivity through $C^*$-algebras*
(`arXiv:2510.17255v1`), proved under standard Lean axioms.

## Main declarations

Proves the algebraic, topological, and dynamical properties of $\mathrm{SExp}(f)$,
$\mathrm{Const}(X)$, $\mathrm{Exp}(f)$, $C_\delta(f)$, subspace local constancy, two-sided
equicontinuity, pointwise expansivity, pseudoexpansivity, strong pseudoexpansivity, and
observable stable/unstable sets $W^s(x, \varphi)$, $W^u(x, \varphi)$, together with a compact
two-point witness on `Set.Icc (0 : ℤ) 1`.

## Source correspondence

Corresponds to `arXiv:2510.17255v1`:
- Section 1: $\mathrm{SExp}(f)$ remarks (lines 168–193), $\mathrm{Const}(X)$ (line 186),
  Theorem 1 (`\label{ex1}`, line 206), Theorem 1(bis) (`\label{ovni}`, line 231), Remark 1
  (line 250), subspace local constancy (line 274), Examples 1–2 (lines 276–284), equicontinuity
  (line 288), Example 3 (lines 348–364), and implications `(1)`–`(6)` (lines 381–389).
- Section 2: $C_\delta(f)$ monotonicity (line 612) and $W^s(x, \varphi)$, $W^u(x, \varphi)$
  (lines 706–715).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2510_17255
open Dynamics

/-! ### Strongly expansive observables $\mathrm{SExp}(f)$ -/

section StronglyExpansiveObservables
variable {X : Type*} [TopologicalSpace X]

/-- Reindexing $i \mapsto -i$ expresses `IsStronglyExpansiveObservableWith` directly in terms of
integer iterates $(f ^ i) x$ and $(f ^ i) y$. -/
theorem isStronglyExpansiveObservableWith_iff_zpow {f : X ≃ₜ X} {ε : ℝ} {φ : C(X, ℂ)} :
    IsStronglyExpansiveObservableWith f ε φ ↔
      0 < ε ∧ ∀ ⦃x y : X⦄, (∀ i : ℤ, ‖φ ((f ^ i) x) - φ ((f ^ i) y)‖ ≤ ε) → φ x = φ y := by
  rw [isStronglyExpansiveObservableWith_iff]
  refine and_congr_right' (forall₂_congr fun x y ↦ imp_congr_left ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩)
  · simpa only [observableAction_apply, neg_neg] using h (-i)
  · simpa only [observableAction_apply] using h (-i)

/-- Strong expansivity of observables is closed under complex scalar multiplication
$c \cdot \varphi$. -/
theorem IsStronglyExpansiveObservable.smul {f : X ≃ₜ X} {φ : C(X, ℂ)} (c : ℂ)
    (hφ : IsStronglyExpansiveObservable f φ) : IsStronglyExpansiveObservable f (c • φ) := by
  rw [isStronglyExpansiveObservable_iff] at hφ ⊢
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, isStronglyExpansiveObservableWith_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp⟩⟩
  · obtain ⟨ε, hεφ⟩ := hφ
    obtain ⟨hε, hexp⟩ := isStronglyExpansiveObservableWith_iff.mp hεφ
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine ⟨‖c‖ * ε, isStronglyExpansiveObservableWith_iff.mpr ⟨mul_pos hc_pos hε,
      fun x y hxy ↦ ?_⟩⟩
    have hφ_eq : φ x = φ y := hexp fun i ↦ by
      have hi := hxy i
      simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, norm_mul] at hi
      exact le_of_mul_le_mul_left hi hc_pos
    simp [hφ_eq]

/-- Complex scalar multiples preserve membership in `stronglyExpansiveObservables`. -/
theorem smul_mem_stronglyExpansiveObservables {f : X ≃ₜ X} (c : ℂ) {φ : C(X, ℂ)}
    (hφ : φ ∈ stronglyExpansiveObservables f) : c • φ ∈ stronglyExpansiveObservables f :=
  mem_stronglyExpansiveObservables_iff.mpr
    ((mem_stronglyExpansiveObservables_iff.mp hφ).smul c)

end StronglyExpansiveObservables

section StronglyExpansiveNonAdditivity

private lemma refl_zpow_apply {X : Type*} [TopologicalSpace X] (i : ℤ) (x : X) :
    (Homeomorph.refl X ^ i) x = x := by
  change ((1 : X ≃ₜ X) ^ i) x = x
  rw [one_zpow]
  rfl

private lemma abs_natCast_sub_ge_one_of_ne {x y : ℕ} (hne : x ≠ y) :
    (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hle : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- On the discrete space $\mathbb{N}$ under $\mathrm{id}_{\mathbb{N}}$, the strongly expansive
observables $\varphi_1(n) = n$ and $\varphi_2(n) = -n + 1 / (n + 2)$ have sum
$(\varphi_1 + \varphi_2)(n) = 1 / (n + 2)$, which is not strongly expansive; hence
$\mathrm{SExp}(f)$ need not be closed under addition. -/
theorem exists_add_notMem_stronglyExpansiveObservables_nat :
    ∃ φ₁ ∈ stronglyExpansiveObservables (Homeomorph.refl ℕ),
      ∃ φ₂ ∈ stronglyExpansiveObservables (Homeomorph.refl ℕ),
        φ₁ + φ₂ ∉ stronglyExpansiveObservables (Homeomorph.refl ℕ) := by
  let φ₁ : C(ℕ, ℂ) := ⟨fun n : ℕ ↦ (n : ℂ), continuous_of_discreteTopology⟩
  let φ₂ : C(ℕ, ℂ) :=
    ⟨fun n : ℕ ↦ -(n : ℂ) + (1 : ℂ) / ((n : ℂ) + 2), continuous_of_discreteTopology⟩
  refine ⟨φ₁, ?_, φ₂, ?_, ?_⟩
  · rw [mem_stronglyExpansiveObservables_iff, isStronglyExpansiveObservable_iff]
    refine ⟨1 / 2, isStronglyExpansiveObservableWith_iff.mpr ⟨by norm_num, fun x y hxy ↦ ?_⟩⟩
    by_contra hne
    have hx_ne : x ≠ y := fun h ↦ hne (congrArg φ₁ h)
    have h0 := hxy 0
    simp only [φ₁, observableAction_apply, neg_zero, refl_zpow_apply, ContinuousMap.coe_mk] at h0
    rw [show (x : ℂ) - (y : ℂ) = (((x : ℝ) - (y : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h0
    linarith [abs_natCast_sub_ge_one_of_ne hx_ne]
  · rw [mem_stronglyExpansiveObservables_iff, isStronglyExpansiveObservable_iff]
    refine ⟨1 / 2, isStronglyExpansiveObservableWith_iff.mpr ⟨by norm_num, fun x y hxy ↦ ?_⟩⟩
    by_contra hne
    have hx_ne : x ≠ y := fun h ↦ hne (congrArg φ₂ h)
    have h0 := hxy 0
    simp only [φ₂, observableAction_apply, neg_zero, refl_zpow_apply, ContinuousMap.coe_mk] at h0
    have hcast : (-(x : ℂ) + (1 : ℂ) / ((x : ℂ) + 2)) - (-(y : ℂ) + (1 : ℂ) / ((y : ℂ) + 2)) =
        ((((y : ℝ) - (x : ℝ) + (1 / ((x : ℝ) + 2) - 1 / ((y : ℝ) + 2))) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h0
    have hx_nn : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy_nn : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hx2 : 0 < (1 : ℝ) / ((x : ℝ) + 2) ∧ (1 : ℝ) / ((x : ℝ) + 2) ≤ 1 / 2 :=
      ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
    have hy2 : 0 < (1 : ℝ) / ((y : ℝ) + 2) ∧ (1 : ℝ) / ((y : ℝ) + 2) ≤ 1 / 2 :=
      ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
    have hdiff_lt : |1 / ((x : ℝ) + 2) - 1 / ((y : ℝ) + 2)| < 1 / 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    have htri : |(y : ℝ) - (x : ℝ)| - |1 / ((x : ℝ) + 2) - 1 / ((y : ℝ) + 2)| ≤
        |(y : ℝ) - (x : ℝ) + (1 / ((x : ℝ) + 2) - 1 / ((y : ℝ) + 2))| := by
      simpa only [sub_neg_eq_add, abs_neg] using
        abs_sub_abs_le_abs_sub ((y : ℝ) - (x : ℝ)) (-(1 / ((x : ℝ) + 2) - 1 / ((y : ℝ) + 2)))
    rw [abs_sub_comm] at htri
    linarith [abs_natCast_sub_ge_one_of_ne hx_ne]
  · intro hmem
    rw [mem_stronglyExpansiveObservables_iff, isStronglyExpansiveObservable_iff] at hmem
    obtain ⟨ε, hεφ⟩ := hmem
    obtain ⟨hε, hexp⟩ := isStronglyExpansiveObservableWith_iff.mp hεφ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ ε := by
      have h1 : 1 / ε < (n : ℝ) + 2 := lt_trans hn (by linarith)
      have hmul : 1 < ((n : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp h1
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    have hbound : ∀ i : ℤ,
        ‖observableAction (Homeomorph.refl ℕ) i (φ₁ + φ₂) n -
          observableAction (Homeomorph.refl ℕ) i (φ₁ + φ₂) (n + 1)‖ ≤ ε := fun i ↦ by
      simp only [φ₁, φ₂, observableAction_apply, refl_zpow_apply, ContinuousMap.add_apply,
        ContinuousMap.coe_mk, add_neg_cancel_left]
      have hcast : (1 : ℂ) / ((n : ℂ) + 2) - (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 2) =
          (((1 / ((n : ℝ) + 2) - 1 / (((n + 1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1 / ((n : ℝ) + 2) :=
        one_div_lt_one_div_of_lt hn_pos (by push_cast; linarith)
      have hpos : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 2) := by positivity
      rw [abs_of_nonneg (by linarith)]
      linarith
    have heq := hexp hbound
    simp only [φ₁, φ₂, ContinuousMap.add_apply, ContinuousMap.coe_mk, add_neg_cancel_left] at heq
    have hdenom : (n : ℂ) + 2 = ((n + 1 : ℕ) : ℂ) + 2 := by
      simpa only [one_div] using inv_inj.mp (by simpa only [one_div] using heq)
    have hnat : n = n + 1 := Nat.cast_injective (R := ℂ) (add_right_cancel hdenom)
    omega

end StronglyExpansiveNonAdditivity

/-! ### Constant observables $\mathrm{Const}(X)$ -/

section ConstObservables

variable {X : Type*} [TopologicalSpace X]

/-- Every constant continuous map `ContinuousMap.const X c` belongs to `constObservables X`. -/
theorem const_mem_constObservables (c : ℂ) :
    ContinuousMap.const X c ∈ constObservables X :=
  mem_constObservables_iff.mpr ⟨c, rfl⟩

/-- An observable $\varphi \in C(X, \mathbb{C})$ belongs to `constObservables X` if and only if it
takes the same value at every pair of points $x, y \in X$. -/
theorem mem_constObservables_iff_forall_eq {φ : C(X, ℂ)} :
    φ ∈ constObservables X ↔ ∀ x y : X, φ x = φ y := by
  rw [mem_constObservables_iff]
  refine ⟨fun ⟨c, hc⟩ x y ↦ by subst hc; rfl, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨0, ContinuousMap.ext fun x ↦ hE.elim x⟩
  · obtain ⟨x₀⟩ := hNE
    exact ⟨φ x₀, ContinuousMap.ext fun x ↦ h x₀ x⟩

/-- The underlying set of the bottom $\mathbb{C}$-subalgebra $\bot \le C(X, \mathbb{C})$ equals
`constObservables X`. -/
theorem coe_bot_subalgebra_eq_constObservables :
    ((⊥ : Subalgebra ℂ C(X, ℂ)) : Set C(X, ℂ)) = constObservables X := by
  rw [Algebra.coe_bot, constObservables_def]
  rfl

/-- The underlying set of the bottom $\mathbb{C}$-$*$-subalgebra $\bot \le C(X, \mathbb{C})$ equals
`constObservables X`. -/
theorem coe_bot_starSubalgebra_eq_constObservables :
    ((⊥ : StarSubalgebra ℂ C(X, ℂ)) : Set C(X, ℂ)) = constObservables X := by
  rw [StarSubalgebra.coe_bot, constObservables_def]
  rfl

end ConstObservables

/-! ### Expansive observables $\mathrm{Exp}(f)$ and common-constant characterizations -/

section ExpansiveObservables

variable {X : Type*} [PseudoMetricSpace X]

/-- For positive $\delta > 0$, membership in `expansiveObservablesWith f δ` is equivalent to
`IsExpansiveObservableWith f δ φ`. -/
theorem mem_expansiveObservablesWith_iff_isExpansiveObservableWith {f : X ≃ₜ X} {δ : ℝ}
    (hδ : 0 < δ) {φ : C(X, ℂ)} :
    φ ∈ expansiveObservablesWith f δ ↔ IsExpansiveObservableWith f δ φ := by
  rw [mem_expansiveObservablesWith_iff, isExpansiveObservableWith_iff]
  exact ⟨fun h ↦ ⟨hδ, h⟩, fun h ↦ h.2⟩

/-- Decreasing the positive scale from $\delta_2$ to $\delta_1 \in (0, \delta_2]$ preserves
`IsExpansiveObservableWith`. -/
theorem IsExpansiveObservableWith.of_le {f : X ≃ₜ X} {δ₁ δ₂ : ℝ} {φ : C(X, ℂ)} (hδ₁ : 0 < δ₁)
    (hle : δ₁ ≤ δ₂) (hφ : IsExpansiveObservableWith f δ₂ φ) :
    IsExpansiveObservableWith f δ₁ φ := by
  rw [isExpansiveObservableWith_iff] at hφ ⊢
  exact ⟨hδ₁, fun _ _ hxy ↦ hφ.2 fun i ↦ (hxy i).trans hle⟩

/-- The fixed-scale observable sets $C_\delta(f)$ are antitone in $\delta$: for $\delta_1 \le
\delta_2$, $C_{\delta_2}(f) \subseteq C_{\delta_1}(f)$. -/
theorem expansiveObservablesWith_anti (f : X ≃ₜ X) : Antitone (expansiveObservablesWith f) := by
  intro δ₁ δ₂ hle φ hφ
  rw [mem_expansiveObservablesWith_iff] at hφ ⊢
  exact fun _ _ hxy ↦ hφ fun i ↦ (hxy i).trans hle

/-- Inclusion $\mathrm{Const}(X) \subseteq \mathrm{Exp}(f)$ on any pseudometric space. -/
theorem constObservables_subset_expansiveObservables (f : X ≃ₜ X) :
    constObservables X ⊆ expansiveObservables f := fun _ hφ ↦
  mem_expansiveObservables_iff.mpr (isExpansiveObservable_iff.mpr
    ⟨1, isExpansiveObservableWith_iff.mpr
      ⟨zero_lt_one, fun x y _ ↦ mem_constObservables_iff_forall_eq.mp hφ x y⟩⟩)

end ExpansiveObservables

section CommonConstantCharacterization

variable {X : Type*} [MetricSpace X]

private noncomputable def distObservable (x : X) : C(X, ℂ) :=
  ⟨fun z ↦ (dist x z : ℂ), Complex.continuous_ofReal.comp (continuous_const.dist continuous_id)⟩

@[simp]
private lemma distObservable_apply (x z : X) : distObservable x z = (dist x z : ℂ) := rfl

/-- A self-homeomorphism $f : X \simeq_t X$ of a metric space is two-sided expansive if and only if
there exists $\delta > 0$ such that for every observable $\varphi \in C(X, \mathbb{C})$, any two
points whose full integer orbits stay within distance $\delta$ belong to the same level set of
$\varphi$. -/
theorem isTwoSidedExpansive_iff_exists_pos_forall_observable (f : X ≃ₜ X) :
    IsTwoSidedExpansive f ↔
      ∃ δ > 0, ∀ φ : C(X, ℂ), ∀ ⦃x y : X⦄,
        (∀ i : ℤ, dist ((f ^ i) x) ((f ^ i) y) ≤ δ) → φ x = φ y := by
  refine ⟨fun ⟨δ, hδ, hexp⟩ ↦ ⟨δ, hδ, fun φ _ _ hxy ↦ congrArg φ (hexp hxy)⟩,
    fun ⟨δ, hδ, hall⟩ ↦ ⟨δ, hδ, fun x y hxy ↦ ?_⟩⟩
  have heq : distObservable x x = distObservable x y := hall (distObservable x) hxy
  have hdist : dist x y = 0 := by
    simpa only [distObservable_apply, dist_self, Complex.ofReal_zero] using
      (Complex.ofReal_injective heq).symm
  exact eq_of_dist_eq_zero hdist

/-- A self-homeomorphism $f : X \simeq_t X$ of a metric space is two-sided expansive if and only if
every observable $\varphi \in C(X, \mathbb{C})$ is expansive for $f$ with a common expansivity
constant $\delta$. -/
theorem isTwoSidedExpansive_iff_exists_common_expansivity_constant (f : X ≃ₜ X) :
    IsTwoSidedExpansive f ↔ ∃ δ : ℝ, ∀ φ : C(X, ℂ), IsExpansiveObservableWith f δ φ := by
  rw [isTwoSidedExpansive_iff_exists_pos_forall_observable]
  refine exists_congr fun δ ↦ ⟨fun ⟨hδ, hall⟩ φ ↦ ?_, fun hall ↦ ?_⟩
  · exact isExpansiveObservableWith_iff.mpr ⟨hδ, hall φ⟩
  · exact ⟨(isExpansiveObservableWith_iff.mp (hall 0)).1,
      fun φ ↦ (isExpansiveObservableWith_iff.mp (hall φ)).2⟩

end CommonConstantCharacterization

/-! ### Compact inclusion $\mathrm{SExp}(f) \subseteq \mathrm{Exp}(f)$, subspace local constancy,
and examples -/

section CompactStronglyExpansive

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- On a compact pseudometric space, every strongly expansive observable of $f : X \simeq_t X$ is an
expansive observable of $f$. -/
theorem IsStronglyExpansiveObservable.isExpansiveObservable {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsStronglyExpansiveObservable f φ) : IsExpansiveObservable f φ := by
  rw [isStronglyExpansiveObservable_iff] at hφ
  obtain ⟨ε, hεφ⟩ := hφ
  obtain ⟨hε, hexp⟩ := isStronglyExpansiveObservableWith_iff.mp hεφ
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
  rw [isExpansiveObservable_iff]
  refine ⟨δ₀ / 2, isExpansiveObservableWith_iff.mpr ⟨half_pos hδ₀, fun x y hxy ↦ hexp fun i ↦ ?_⟩⟩
  have hlt : dist ((f ^ (-i)) x) ((f ^ (-i)) y) < δ₀ :=
    lt_of_le_of_lt (hxy (-i)) (half_lt_self hδ₀)
  simpa only [observableAction_apply, dist_eq_norm] using (huc hlt).le

/-- On a compact pseudometric space, $\mathrm{SExp}(f) \subseteq \mathrm{Exp}(f)$. -/
theorem stronglyExpansiveObservables_subset_expansiveObservables (f : X ≃ₜ X) :
    stronglyExpansiveObservables f ⊆ expansiveObservables f := fun _ hφ ↦
  mem_expansiveObservables_iff.mpr
    (mem_stronglyExpansiveObservables_iff.mp hφ).isExpansiveObservable

end CompactStronglyExpansive

section LocallyConstantOnSubspace

variable {X : Type*} [TopologicalSpace X]

/-- Image-singleton characterization of `IsLocallyConstantOnSubspace`: $\varphi$ is locally
constant on $X'$ if and only if every $x \in X'$ admits $U \in \mathcal{N}(x)$ with
$\varphi(U \cap X') = \{\varphi(x)\}$. -/
theorem isLocallyConstantOnSubspace_iff_image {X' : Set X} {φ : C(X, ℂ)} :
    IsLocallyConstantOnSubspace X' φ ↔
      ∀ x ∈ X', ∃ U ∈ nhds x, φ '' (U ∩ X') = {φ x} := by
  rw [isLocallyConstantOnSubspace_iff]
  refine forall₂_congr fun x hx ↦ exists_congr fun U ↦ and_congr_right fun hU ↦ ⟨fun h ↦ ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_singleton_iff.mpr (h y hy)
    · rintro _ rfl
      exact ⟨x, ⟨mem_of_mem_nhds hU, hx⟩, rfl⟩
  · intro himg y hy
    have hmem : φ y ∈ ({φ x} : Set ℂ) := himg ▸ ⟨y, hy, rfl⟩
    exact Set.mem_singleton_iff.mp hmem

/-- `IsLocallyConstantOnSubspace X' φ` holds if and only if the subspace restriction
`φ.restrict X' : C(X', ℂ)` satisfies `IsLocallyConstant`. -/
theorem isLocallyConstantOnSubspace_iff_restrict {X' : Set X} {φ : C(X, ℂ)} :
    IsLocallyConstantOnSubspace X' φ ↔ IsLocallyConstant (φ.restrict X') := by
  rw [IsLocallyConstant.iff_eventually_eq, isLocallyConstantOnSubspace_iff]
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨U, hU, hconst⟩ := h x hx
    rw [nhds_subtype_eq_comap, Filter.eventually_comap]
    refine Filter.mem_of_superset hU ?_
    rintro y hyU ⟨z, hz⟩ rfl
    exact hconst z ⟨hyU, hz⟩
  · have hev := h ⟨x, hx⟩
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
    exact ⟨_, hev, fun y ⟨hyU, hyX'⟩ ↦ hyU ⟨y, hyX'⟩ rfl⟩

/-- Local constancy on the ambient space `Set.univ` coincides with `IsLocallyConstant φ`. -/
theorem isLocallyConstantOnSubspace_univ_iff {φ : C(X, ℂ)} :
    IsLocallyConstantOnSubspace Set.univ φ ↔ IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_eventually_eq, isLocallyConstantOnSubspace_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
  · obtain ⟨U, hU, hconst⟩ := h trivial
    exact Filter.mem_of_superset hU fun y hy ↦ hconst y ⟨hy, trivial⟩
  · exact ⟨_, h, fun y ⟨hy, _⟩ ↦ hy⟩

end LocallyConstantOnSubspace

section ExpansiveObservableExamples

variable {X : Type*} [PseudoMetricSpace X]

/-- Every expansive observable of the identity homeomorphism `Homeomorph.refl X` on a pseudometric
space is locally constant. -/
theorem IsExpansiveObservable.isLocallyConstant_of_refl {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable (Homeomorph.refl X) φ) : IsLocallyConstant φ := by
  rw [isExpansiveObservable_iff] at hφ
  obtain ⟨δ, hδφ⟩ := hφ
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hδφ
  refine (IsLocallyConstant.iff_exists_open φ).mpr fun x ↦
    ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y hy ↦ hexp fun i ↦ ?_⟩
  rw [refl_zpow_apply, refl_zpow_apply]
  exact (Metric.mem_ball.mp hy).le

/-- Any self-homeomorphism of a pseudometric space admitting an injective expansive observable is
two-sided expansive. -/
theorem IsExpansiveObservable.isTwoSidedExpansive_of_injective {f : X ≃ₜ X} {φ : C(X, ℂ)}
    (hφ : IsExpansiveObservable f φ) (hinj : Function.Injective φ) : IsTwoSidedExpansive f := by
  rw [isExpansiveObservable_iff] at hφ
  obtain ⟨δ, hδφ⟩ := hφ
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hδφ
  exact ⟨δ, hδ, fun _ _ hxy ↦ hinj (hexp hxy)⟩

end ExpansiveObservableExamples

/-! ### Equicontinuity, pointwise expansivity, and pseudoexpansivity -/

section Equicontinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- `IsTwoSidedEquicontinuous f` is equivalent to `UniformEquicontinuous` of the full
integer-iterate family $i \mapsto f^i$. -/
theorem isTwoSidedEquicontinuous_iff_uniformEquicontinuous {f : X ≃ₜ X} :
    IsTwoSidedEquicontinuous f ↔ UniformEquicontinuous (fun i : ℤ ↦ ⇑(f ^ i)) := by
  rw [Metric.uniformEquicontinuous_iff, isTwoSidedEquicontinuous_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hle⟩ := h (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun x y hxy i ↦ lt_of_le_of_lt (hle hxy.le i) (half_lt_self hε)⟩
  · obtain ⟨δ₀, hδ₀, hlt⟩ := h ε hε
    exact ⟨δ₀ / 2, half_pos hδ₀,
      fun x y hxy i ↦ (hlt x y (lt_of_le_of_lt hxy (half_lt_self hδ₀)) i).le⟩

private lemma isometry_iterate {g : X → X} (hg : Isometry g) (n : ℕ) : Isometry (g^[n]) := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hg.comp ih

private lemma isometry_homeomorph_zpow_dist {f : X ≃ₜ X} (hf : Isometry f) (i : ℤ) (x y : X) :
    dist ((f ^ i) x) ((f ^ i) y) = dist x y := by
  have hsymm : Isometry f.symm := fun a b ↦ by
    calc edist (f.symm a) (f.symm b)
        = edist (f (f.symm a)) (f (f.symm b)) := (hf (f.symm a) (f.symm b)).symm
      _ = edist a b := by rw [f.apply_symm_apply, f.apply_symm_apply]
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact (isometry_iterate hf n).dist_eq x y
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    exact (isometry_iterate hsymm (n + 1)).dist_eq x y

/-- Every isometric self-homeomorphism of a pseudometric space is two-sided equicontinuous. -/
theorem isTwoSidedEquicontinuous_of_isometry {f : X ≃ₜ X} (hf : Isometry f) :
    IsTwoSidedEquicontinuous f :=
  isTwoSidedEquicontinuous_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun x y hxy i ↦ (isometry_homeomorph_zpow_dist hf i x y).le.trans hxy⟩

end Equicontinuity

section PointwiseExpansiveAndDiagram

/-- Every two-sided expansive self-homeomorphism of a pseudometric space is pointwise expansive. -/
theorem isPointwiseExpansive_of_isTwoSidedExpansive {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) : IsPointwiseExpansive f := by
  obtain ⟨δ, hδ, hexp⟩ := hf
  exact isPointwiseExpansive_iff.mpr fun _ ↦ ⟨δ, hδ, fun _ hxy ↦ hexp hxy⟩

/-- On a metric space, any self-homeomorphism $f : X \simeq_t X$ whose expansive observables fill
all of $C(X, \mathbb{C})$ is pointwise expansive. -/
theorem isPointwiseExpansive_of_expansiveObservables_eq_univ {X : Type*} [MetricSpace X]
    {f : X ≃ₜ X} (h : expansiveObservables f = Set.univ) : IsPointwiseExpansive f := by
  rw [isPointwiseExpansive_iff]
  intro x
  have hmem : distObservable x ∈ expansiveObservables f := h ▸ Set.mem_univ _
  rw [mem_expansiveObservables_iff, isExpansiveObservable_iff] at hmem
  obtain ⟨δ, hδφ⟩ := hmem
  obtain ⟨hδ, hexp⟩ := isExpansiveObservableWith_iff.mp hδφ
  refine ⟨δ, hδ, fun y hxy ↦ ?_⟩
  have heq : distObservable x x = distObservable x y := hexp hxy
  have hdist : dist x y = 0 := by
    simpa only [distObservable_apply, dist_self, Complex.ofReal_zero] using
      (Complex.ofReal_injective heq).symm
  exact eq_of_dist_eq_zero hdist

/-- Every two-sided expansive self-homeomorphism $f : X \simeq_t X$ of a pseudometric space
satisfies $\mathrm{Exp}(f) = C(X, \mathbb{C})$. -/
theorem expansiveObservables_eq_univ_of_isTwoSidedExpansive {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hf : IsTwoSidedExpansive f) : expansiveObservables f = Set.univ := by
  obtain ⟨δ, hδ, hexp⟩ := hf
  exact Set.eq_univ_of_forall fun φ ↦
    mem_expansiveObservables_iff.mpr (isExpansiveObservable_iff.mpr
      ⟨δ, isExpansiveObservableWith_iff.mpr ⟨hδ, fun _ _ hxy ↦ congrArg φ (hexp hxy)⟩⟩)

/-- On a compact pseudometric space, if every observable is strongly expansive for $f$, then every
observable is expansive for $f$. -/
theorem expansiveObservables_eq_univ_of_stronglyExpansiveObservables_eq_univ {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (h : stronglyExpansiveObservables f = Set.univ) :
    expansiveObservables f = Set.univ :=
  Set.eq_univ_of_univ_subset (h ▸ stronglyExpansiveObservables_subset_expansiveObservables f)

/-- If every observable is strongly expansive for $f : X \simeq_t X$, then $f$ is strongly
pseudoexpansive. -/
theorem isStronglyPseudoexpansive_of_stronglyExpansiveObservables_eq_univ {X : Type*}
    [TopologicalSpace X] {f : X ≃ₜ X} (h : stronglyExpansiveObservables f = Set.univ) :
    IsStronglyPseudoexpansive f := by
  rw [isStronglyPseudoexpansive_iff, h]
  exact dense_univ

/-- If every observable is expansive for $f : X \simeq_t X$, then $f$ is pseudoexpansive. -/
theorem isPseudoexpansive_of_expansiveObservables_eq_univ {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (h : expansiveObservables f = Set.univ) :
    IsPseudoexpansive f := by
  rw [isPseudoexpansive_iff, h]
  exact dense_univ

/-- On a compact pseudometric space, every strongly pseudoexpansive self-homeomorphism is
pseudoexpansive. -/
theorem IsStronglyPseudoexpansive.isPseudoexpansive {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X ≃ₜ X} (hf : IsStronglyPseudoexpansive f) :
    IsPseudoexpansive f :=
  isPseudoexpansive_iff.mpr
    ((isStronglyPseudoexpansive_iff.mp hf).mono
      (stronglyExpansiveObservables_subset_expansiveObservables f))

end PointwiseExpansiveAndDiagram

/-! ### Observable stable and unstable sets $W^s(x, \varphi)$ and $W^u(x, \varphi)$ -/

section ObservableStableUnstableSets

/-- The observable unstable set $W^u(x, \varphi)$ of $f$ coincides with the observable stable set
$W^s(x, \varphi)$ of $f^{-1}$. -/
theorem observableUnstableSet_eq_observableStableSet_symm {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (x : X) (φ : C(X, ℂ)) :
    observableUnstableSet f x φ = observableStableSet f.symm x φ := by
  ext y
  simp only [mem_observableUnstableSet_iff, mem_observableStableSet_iff, homeomorph_symm_zpow_apply]

private def strictSubseq (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0
  | m + 1 => g (strictSubseq g m + 1)

/-- On a compact metric space, the global stable set $W^s(x)$ equals the intersection of the
observable stable sets $W^s(x, \varphi)$ over all observables $\varphi \in C(X, \mathbb{C})$. -/
theorem stableSet_eq_iInter_observableStableSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (x : X) :
    stableSet f x = ⋂ φ : C(X, ℂ), observableStableSet f x φ := by
  ext y
  simp only [mem_stableSet_iff, Set.mem_iInter, mem_observableStableSet_iff]
  refine ⟨fun hy φ ↦ ?_, fun hy ↦ ?_⟩
  · rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous φ.continuous) ε hε
    obtain ⟨N, hN⟩ := hy δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN n hn
    rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
    exact huc hlt
  · by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist ((f ^ (n : ℤ)) x) ((f ^ (n : ℤ)) y) := fun N ↦ by
      obtain ⟨n, hn, hge⟩ := hfreq N
      exact ⟨n, hn, by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hge⟩
    choose g hg_ge hg_dist using hfreq'
    let k : ℕ → ℕ := strictSubseq g
    have hk_mono : StrictMono k :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hg_ge (k m + 1))
    have hk_dist : ∀ m : ℕ, ε ≤ dist ((f ^ (k m : ℤ)) x) ((f ^ (k m : ℤ)) y) := fun m ↦ by
      cases m with
      | zero => exact hg_dist 0
      | succ m => exact hg_dist (k m + 1)
    obtain ⟨⟨a, b⟩, -, ψ, hψ_mono, hψ_tend⟩ :=
      isCompact_univ.tendsto_subseq
        (x := fun m : ℕ ↦ ((f ^ (k m : ℤ)) x, (f ^ (k m : ℤ)) y)) (fun _ ↦ Set.mem_univ _)
    have hab_ge : ε ≤ dist a b :=
      ge_of_tendsto ((continuous_fst.dist continuous_snd).continuousAt.tendsto.comp hψ_tend)
        (Filter.Eventually.of_forall fun j ↦ hk_dist (ψ j))
    let φ : C(X, ℂ) := distObservable a
    have hlim0 : Filter.Tendsto
        (fun j : ℕ ↦ ‖φ ((f ^ (k (ψ j) : ℤ)) x) - φ ((f ^ (k (ψ j) : ℤ)) y)‖)
        Filter.atTop (nhds 0) :=
      (hy φ).comp (hk_mono.comp hψ_mono).tendsto_atTop
    have hcont_norm : Continuous (fun p : X × X ↦ ‖φ p.1 - φ p.2‖) :=
      ((φ.continuous.comp continuous_fst).sub (φ.continuous.comp continuous_snd)).norm
    have hlim_ab : Filter.Tendsto
        (fun j : ℕ ↦ ‖φ ((f ^ (k (ψ j) : ℤ)) x) - φ ((f ^ (k (ψ j) : ℤ)) y)‖)
        Filter.atTop (nhds ‖φ a - φ b‖) :=
      hcont_norm.continuousAt.tendsto.comp hψ_tend
    have hnorm_zero : ‖φ a - φ b‖ = 0 := tendsto_nhds_unique hlim_ab hlim0
    have hnorm_eq : ‖φ a - φ b‖ = dist a b := by
      simp only [φ, distObservable_apply, dist_self, Complex.ofReal_zero, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    linarith

/-- On a compact metric space, the global unstable set $W^u(x)$ equals the intersection of the
observable unstable sets $W^u(x, \varphi)$ over all observables $\varphi \in C(X, \mathbb{C})$. -/
theorem unstableSet_eq_iInter_observableUnstableSet {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (x : X) :
    unstableSet f x = ⋂ φ : C(X, ℂ), observableUnstableSet f x φ := by
  rw [unstableSet_eq_stableSet_symm, stableSet_eq_iInter_observableStableSet]
  exact Set.iInter_congr fun φ ↦ (observableUnstableSet_eq_observableStableSet_symm f x φ).symm

end ObservableStableUnstableSets

/-! ### Non-degenerate compact non-vacuity witness -/

section NonVacuityWitness

/-- On the two-point compact metric space `Set.Icc (0 : ℤ) 1` with `Homeomorph.refl`, every
observable is strongly expansive, the identity is strongly pseudoexpansive, and there exists a
nonconstant strongly expansive observable. -/
theorem exists_nonconst_stronglyExpansiveObservable_and_isStronglyPseudoexpansive_compact :
    stronglyExpansiveObservables (Homeomorph.refl (Set.Icc (0 : ℤ) 1)) = Set.univ ∧
      IsStronglyPseudoexpansive (Homeomorph.refl (Set.Icc (0 : ℤ) 1)) ∧
      ∃ φ ∈ stronglyExpansiveObservables (Homeomorph.refl (Set.Icc (0 : ℤ) 1)),
        φ ∉ constObservables (Set.Icc (0 : ℤ) 1) := by
  let p₀ : Set.Icc (0 : ℤ) 1 := ⟨0, by norm_num⟩
  let p₁ : Set.Icc (0 : ℤ) 1 := ⟨1, by norm_num⟩
  have hmem_pair : ∀ x : Set.Icc (0 : ℤ) 1, x = p₀ ∨ x = p₁ := fun x ↦ by
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp x.2
    rcases show x.1 = 0 ∨ x.1 = 1 by omega with h0 | h1
    · exact Or.inl (Subtype.ext h0)
    · exact Or.inr (Subtype.ext h1)
  have huniv : stronglyExpansiveObservables (Homeomorph.refl (Set.Icc (0 : ℤ) 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun φ ↦ ?_
    rw [mem_stronglyExpansiveObservables_iff, isStronglyExpansiveObservable_iff]
    by_cases hval : φ p₀ = φ p₁
    · refine ⟨1, isStronglyExpansiveObservableWith_iff.mpr ⟨zero_lt_one, fun x y _ ↦ ?_⟩⟩
      rcases hmem_pair x with rfl | rfl <;> rcases hmem_pair y with rfl | rfl <;> simp [hval]
    · have hpos : 0 < ‖φ p₀ - φ p₁‖ := norm_sub_pos_iff.mpr hval
      refine ⟨‖φ p₀ - φ p₁‖ / 2,
        isStronglyExpansiveObservableWith_iff.mpr ⟨half_pos hpos, fun x y hxy ↦ ?_⟩⟩
      have h0 := hxy 0
      simp only [observableAction_apply, neg_zero, refl_zpow_apply] at h0
      rcases hmem_pair x with rfl | rfl <;> rcases hmem_pair y with rfl | rfl
      · rfl
      · linarith
      · rw [norm_sub_rev] at h0
        linarith
      · rfl
  refine ⟨huniv, isStronglyPseudoexpansive_of_stronglyExpansiveObservables_eq_univ huniv, ?_⟩
  let φ : C(Set.Icc (0 : ℤ) 1, ℂ) := ⟨fun x ↦ (x.1 : ℂ), continuous_of_discreteTopology⟩
  refine ⟨φ, huniv ▸ Set.mem_univ φ, fun hconst ↦ ?_⟩
  have heq : φ p₀ = φ p₁ := mem_constObservables_iff_forall_eq.mp hconst p₀ p₁
  simp only [φ, p₀, p₁, ContinuousMap.coe_mk, Int.cast_zero, Int.cast_one, zero_ne_one] at heq

end NonVacuityWitness

end Papers.arxiv_2510_17255
