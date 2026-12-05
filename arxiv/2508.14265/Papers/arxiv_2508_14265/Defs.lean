module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.MaioranaMcFarland
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Preliminaries, Generalized Maiorana–McFarland Hierarchy, and Affine Two-Flat Partitions

This module formalizes Section 2 (`\label{sec:prel}` and `\label{sec:conc}`) of Kudin, Pasalic,
Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"* (`arXiv:2508.14265`), under
standard Lean axioms, and establishes the shared canonical definitions and APIs for almost
Maiorana–McFarland Boolean functions in $\mathcal{GMM}_{m+1}$ and partitions into $2$-dimensional
affine subspaces over $\mathbb{F}_2$:

1. **Section 2 preliminaries and $\mathcal{GMM}_{m+k}$ hierarchy**:
   Dillon's $\mathcal{M}^\#$ criterion (`dillon_mem_mmCompletedClass_iff`), the $m$-dimensional
   bound on $\mathcal{M}$-subspaces of bent functions, the strict $\mathcal{GMM}_{m+k}$ boundary
   cases $k = 0$ and $k = m - 1$ alongside non-bentness of reversed $(m+k) \times (m-k)$ forms for
   $k > 0$, hierarchy monotonicity, the fiber Walsh characterization of bentness in
   $\mathcal{GMM}_{m+k}$ (both sufficiency and Logachev's necessity), and Carlet's
   $\mathcal{M}$-subspace criterion for $\mathcal{GMM}_{m+k}^\#$.
2. **Almost Maiorana–McFarland forms and affine $2$-flat fiber partitions**:
   `almostMMForm`, `fiberFinset`, `fiberWeight`, `HasOddFiberWeights`, `IsTwoDimAffineFlat` (built
   directly on `AffineSubspace (ZMod 2) V`), its four-point zero-sum characterization over
   $\mathbb{F}_2$, `IsTwoFlatPartition`, `IsNonProperTwoFlatPartition`, `IsProperTwoFlatPartition`,
   and `IsTrivialTwoFlatPartition`.

## Main declarations

- `Papers.arxiv_2508_14265.dillon_mem_mmCompletedClass_iff`,
  `Papers.arxiv_2508_14265.evenMMForm_zero_mem_mmClass_iff`,
  `Papers.arxiv_2508_14265.gmmClass_max_eq_univ`,
  `Papers.arxiv_2508_14265.not_isBentZMod2_reverse_mmForm`,
  `Papers.arxiv_2508_14265.isBentZMod2_evenMMForm_of_regular_and_fiber_walsh`,
  `Papers.arxiv_2508_14265.isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh`,
  `Papers.arxiv_2508_14265.carlet_mem_gmmCompletedClass_iff`.
- `Papers.arxiv_2508_14265.almostMMForm`, `Papers.arxiv_2508_14265.fiberFinset`,
  `Papers.arxiv_2508_14265.fiberWeight`, `Papers.arxiv_2508_14265.HasOddFiberWeights`,
  `Papers.arxiv_2508_14265.IsTwoDimAffineFlat`,
  `Papers.arxiv_2508_14265.isTwoDimAffineFlat_coe_finset_iff`,
  `Papers.arxiv_2508_14265.IsTwoFlatPartition`,
  `Papers.arxiv_2508_14265.IsNonProperTwoFlatPartition`,
  `Papers.arxiv_2508_14265.IsProperTwoFlatPartition`,
  `Papers.arxiv_2508_14265.IsTrivialTwoFlatPartition`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`):

- Lemma 2.1 (`\label{lem M-M second}`, L356–361): `dillon_mem_mmCompletedClass_iff`.
- Definition 2.2 & prose (L366–378): `BooleanFunction.IsMSubspace`,
  `mSubspace_finrank_le_of_isBentZMod2`, `isMSubspace_canonicalEqual_equalMMForm`.
- Definition 2.3 (`\label{def:GMMclass}`, L389–399):
  `BooleanFunction.evenMMForm`, `BooleanFunction.gmmClass`.
- Remark 2.4 (`\label{rem:GMMcases}`, L400–414): `evenMMForm_zero_mem_mmClass_iff`,
  `gmmClass_max_eq_univ`, `not_isBentZMod2_reverse_mmForm`, `gmmClass_subset_of_le`,
  `gmmCompletedClass_subset_of_le`.
- Proposition 2.5 (`\label{prop:suffic_g_k}`, L419–428, and Logachev et al.
  iff at L415 & L462): `isBentZMod2_evenMMForm_of_regular_and_fiber_walsh`,
  `isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh`.
- Proposition 2.6 (`\label{prop: genclasschar}`, L433–437): `carlet_mem_gmmCompletedClass_iff`.
- Shared carriers for Sections 3–5: `almostMMForm`, `IsTwoDimAffineFlat`, `IsTwoFlatPartition`,
  `HasOddFiberWeights`, `IsNonProperTwoFlatPartition`, `IsProperTwoFlatPartition`,
  `IsTrivialTwoFlatPartition`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma sub_eq_add_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x y : G) :
    x - y = x + y := by
  have hy : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
  rw [sub_eq_add_neg, hy]

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_zmod2, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

/-! ### Section 2: Preliminaries and the $\mathcal{GMM}_{m+k}$ Hierarchy -/

/-- Dillon's criterion for membership of a bent Boolean function $f : \mathbb{F}_2^{2m} \to
\mathbb{F}_2$ in the completed Maiorana–McFarland class $\mathcal{M}^\#$: a bent function $f$
belongs to $\mathcal{M}^\#$ if and only if there exists an $m$-dimensional subspace
$U \le \mathbb{F}_2^{2m}$ on which all second-order directional derivatives $D_a D_b f$ vanish. -/
theorem dillon_mem_mmCompletedClass_iff {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) :
    f ∈ mmCompletedClass m ↔
      ∃ U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) U = m ∧ IsMSubspace f U := by
  rw [mem_mmCompletedClass_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

/-- Every $\mathcal{M}$-subspace $V \le \mathbb{F}_2^{2m}$ of a bent Boolean function on
$\mathbb{F}_2^{2m}$ has dimension at most $m$. -/
theorem mSubspace_finrank_le_of_isBentZMod2 {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) (hV : IsMSubspace f V) :
    Module.finrank (ZMod 2) V ≤ m :=
  finrank_le_of_isBentZMod2_of_isMSubspace hf hV

/-- For every Maiorana–McFarland form $f(x, y) = x \cdot \pi(y) + h(y)$ on
$\mathbb{F}_2^m \times \mathbb{F}_2^m$, the canonical subspace $\mathbb{F}_2^m \times \{0_m\}$ is an
$m$-dimensional $\mathcal{M}$-subspace of $f$. -/
theorem isMSubspace_canonicalEqual_equalMMForm {m : ℕ}
    (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2) :
    IsMSubspace (equalMMForm π h) (canonicalEqualMSubspace m) ∧
      Module.finrank (ZMod 2) (canonicalEqualMSubspace m) = m :=
  ⟨isMSubspace_canonicalEqualMSubspace_equalMMForm π h, finrank_canonicalEqualMSubspace m⟩

/-- At $k = 0$, the generalized Maiorana–McFarland form $f(x, y) = x \cdot \phi(y) + h(y)$ on
$\mathbb{F}_2^m \times \mathbb{F}_2^m$ belongs to the strict Maiorana–McFarland bent class
$\mathcal{M}$ if and only if $\phi$ permutes $\mathbb{F}_2^m$. -/
theorem evenMMForm_zero_mem_mmClass_iff {m : ℕ}
    (φ : (Fin (m + 0) → ZMod 2) → (Fin (m - 0) → ZMod 2))
    (h : (Fin (m + 0) → ZMod 2) → ZMod 2) :
    evenMMForm (Nat.zero_le m) φ h ∈ mmClass m ↔ Function.Bijective φ := by
  change equalMMForm φ h ∈ mmClass m ↔ Function.Bijective φ
  constructor
  · intro hmem
    have hbent : IsBentZMod2 (equalMMForm φ h) := isBentZMod2_of_mem_mmClass hmem
    exact (isBentZMod2_equalMMForm_iff φ h).mp hbent
  · intro hbij
    exact equalMMForm_mem_mmClass hbij h

/-- In the extreme case $k = m - 1$ ($m \ge 1$), the strict class $\mathcal{GMM}_{2m-1}$ covers all
Boolean functions on $\mathbb{F}_2^{2m}$. -/
theorem gmmClass_max_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    gmmClass m (m - 1) = Set.univ :=
  gmmClass_sub_one_eq_univ hm

/-- Reversing the block dimensions to $f : \mathbb{F}_2^{m+k} \times \mathbb{F}_2^{m-k} \to
\mathbb{F}_2$ via $f(x, y) = x \cdot \phi(y) + h(y)$ for $0 < k \le m$ never produces a bent
Boolean function on $\mathbb{F}_2^{2m}$, since $\mathbb{F}_2^{m+k} \times \{0_{m-k}\}$ is an
$(m + k)$-dimensional $\mathcal{M}$-subspace exceeding the $m$-dimensional bent bound. -/
theorem not_isBentZMod2_reverse_mmForm {m k : ℕ} (hk0 : 0 < k) (hk : k ≤ m)
    (φ : (Fin (m - k) → ZMod 2) → (Fin (m + k) → ZMod 2))
    (h : (Fin (m - k) → ZMod 2) → ZMod 2) :
    ¬ IsBentZMod2 (fun z : Fin (2 * m) → ZMod 2 ↦
      mmForm φ h ((finCastLinearEquiv (by omega : (m + k) + (m - k) = 2 * m)).symm z)) := by
  intro hbent
  let e := finCastLinearEquiv (by omega : (m + k) + (m - k) = 2 * m)
  let U := (canonicalMSubspace (m + k) (m - k)).map e.toLinearMap
  have hU_m : IsMSubspace (fun z ↦ mmForm φ h (e.symm z)) U := by
    intro a ha b hb
    rcases Submodule.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Submodule.mem_map.mp hb with ⟨b', hb', rfl⟩
    ext z
    have hsd : secondDeriv (e.toLinearMap a') (e.toLinearMap b')
        (fun w ↦ mmForm φ h (e.symm w)) z =
        secondDeriv a' b' (mmForm φ h) (e.symm z) := by
      simp [secondDeriv_apply, map_add]
    rw [hsd, isMSubspace_canonicalMSubspace_mmForm φ h a' ha' b' hb', Pi.zero_apply, Pi.zero_apply]
  have hrank : Module.finrank (ZMod 2) U = m + k := by
    rw [LinearEquiv.finrank_map_eq, finrank_canonicalMSubspace]
  have hle := finrank_le_of_isBentZMod2_of_isMSubspace hbent hU_m
  omega

/-- Monotonicity of the strict generalized Maiorana–McFarland classes: for $k_1 \le k_2 \le m$,
$\mathcal{GMM}_{m+k_1} \subseteq \mathcal{GMM}_{m+k_2}$. -/
theorem gmmClass_subset_of_le {m k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    gmmClass m k₁ ⊆ gmmClass m k₂ :=
  gmmClass_mono hk₁₂ hk₂

/-- Monotonicity of the completed generalized Maiorana–McFarland classes: for $k_1 \le k_2 \le m$,
$\mathcal{GMM}_{m+k_1}^\# \subseteq \mathcal{GMM}_{m+k_2}^\#$. -/
theorem gmmCompletedClass_subset_of_le {m k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    gmmCompletedClass m k₁ ⊆ gmmCompletedClass m k₂ :=
  gmmCompletedClass_mono hk₁₂ hk₂

/-! ### FiberFinset, Fiber Walsh Characterization, and Carlet's Criterion -/

/-- Finite fiber $\phi^{-1}(b) = \{y \mid \phi(y) = b\}$ of a map $\phi : \alpha \to \beta$ on a
finite domain $\alpha$. -/
def fiberFinset {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) (b : β) : Finset α :=
  Finset.univ.filter (fun y ↦ φ y = b)

lemma fiberFinset_def {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) (b : β) :
    fiberFinset φ b = Finset.univ.filter (fun y ↦ φ y = b) := by rfl

@[simp, grind =] lemma mem_fiberFinset_iff {α β : Type*} [Fintype α] [DecidableEq β]
    {φ : α → β} {b : β} {y : α} :
    y ∈ fiberFinset φ b ↔ φ y = b := by
  simp [fiberFinset_def]

@[simp] lemma coe_fiberFinset {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) (b : β) :
    (fiberFinset φ b : Set α) = {y : α | φ y = b} := by
  ext y; simp

lemma card_fiberFinset_of_isRegularFiber {α β : Type*} [Fintype α] [DecidableEq β]
    {φ : α → β} {r : ℕ} (hreg : IsRegularFiber r φ) (b : β) :
    (fiberFinset φ b).card = r := by
  simpa [fiberFinset_def] using isRegularFiber_iff.mp hreg b

lemma isRegularFiber_iff_card_fiberFinset {α β : Type*} [Fintype α] [DecidableEq β]
    {φ : α → β} {r : ℕ} :
    IsRegularFiber r φ ↔ ∀ b : β, (fiberFinset φ b).card = r := by
  simp [isRegularFiber_iff, fiberFinset_def]

lemma disjoint_fiberFinset {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β)
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    Disjoint (fiberFinset φ b₁) (fiberFinset φ b₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((mem_fiberFinset_iff.mp hy₁).symm.trans (mem_fiberFinset_iff.mp hy₂))

lemma sum_fiberFinset_eq_sum_univ {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (φ : α → β) (g : α → M) :
    (∑ b : β, ∑ y ∈ fiberFinset φ b, g y) = ∑ y : α, g y := by
  simpa [fiberFinset_def] using
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _) g)

/-- Sufficient condition for bentness of $f(x, y) = x \cdot \phi(y) + h(y)$ in
$\mathcal{GMM}_{m+k}$: if $\bigl|\sum_{y : \phi(y) = \alpha} (-1)^{h(y) + \beta \cdot y}\bigr| =
2^k$ for all $\alpha \in \mathbb{F}_2^{m-k}$ and $\beta \in \mathbb{F}_2^{m+k}$, then $f$ is bent
(forcing $\phi$ to be $2^{2k}$-to-$1$ via Parseval). -/
theorem isBentZMod2_evenMMForm_of_regular_and_fiber_walsh {m k : ℕ} (hk : k ≤ m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    {h : (Fin (m + k) → ZMod 2) → ZMod 2}
    (hwalsh : ∀ (α : Fin (m - k) → ZMod 2) (β : Fin (m + k) → ZMod 2),
      |∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)| = (2 : ℤ) ^ k) :
    IsBentZMod2 (evenMMForm hk φ h) := by
  rw [isBentZMod2_even_iff_abs_eq]
  intro ω
  obtain ⟨⟨α, β⟩, rfl⟩ := (evenBlockEquiv m k hk).surjective ω
  rw [walshHadamardInt_evenMMForm, ← fiberFinset_def, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (m - k)), hwalsh α β,
    ← pow_add, show m - k + k = m by omega]

/-- Complete necessary and sufficient fiber Walsh characterization of bentness in
$\mathcal{GMM}_{m+k}$ (Logachev–Salnikov–Yashchenko): $f(x, y) = x \cdot \phi(y) + h(y)$ is bent on
$\mathbb{F}_2^{2m}$ if and only if $\phi$ is $2^{2k}$-to-$1$ and every fiber exponential sum has
magnitude $2^k$. -/
theorem isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh {m k : ℕ} (hk : k ≤ m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    {h : (Fin (m + k) → ZMod 2) → ZMod 2} :
    IsBentZMod2 (evenMMForm hk φ h) ↔
      IsRegularFiber (2 ^ (2 * k)) φ ∧
        ∀ (α : Fin (m - k) → ZMod 2) (β : Fin (m + k) → ZMod 2),
          |∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)| = (2 : ℤ) ^ k := by
  refine ⟨fun hbent ↦ ?_, fun ⟨_, hw⟩ ↦
    isBentZMod2_evenMMForm_of_regular_and_fiber_walsh hk hw⟩
  have hw : ∀ (α : Fin (m - k) → ZMod 2) (β : Fin (m + k) → ZMod 2),
      |∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)| = (2 : ℤ) ^ k := by
    intro α β
    have hω := (isBentZMod2_even_iff_abs_eq (evenMMForm hk φ h)).mp hbent
      (evenBlockEquiv m k hk (α, β))
    rw [walshHadamardInt_evenMMForm, ← fiberFinset_def, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (m - k))] at hω
    have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ (m - k) * (2 : ℤ) ^ k := by
      rw [← pow_add, show m - k + k = m by omega]
    rw [hpow] at hω
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (m - k) ≠ 0) hω
  refine ⟨isRegularFiber_iff_card_fiberFinset.mpr fun α ↦ ?_, hw⟩
  have hparseval :
      (∑ β : Fin (m + k) → ZMod 2,
        (∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)) ^ 2) =
      (2 : ℤ) ^ (m + k) * (fiberFinset φ α).card := by
    calc
      (∑ β : Fin (m + k) → ZMod 2,
          (∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)) ^ 2)
        = ∑ β : Fin (m + k) → ZMod 2,
            ∑ y₁ ∈ fiberFinset φ α, ∑ y₂ ∈ fiberFinset φ α,
              zmod2SignInt (h y₁ + h y₂) * zmod2SignInt (dotProduct (y₁ + y₂) β) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [← zmod2SignInt_add, ← zmod2SignInt_add]
            congr 1
            rw [dotProduct_comm β y₁, dotProduct_comm β y₂, add_dotProduct]
            abel
      _ = ∑ y₁ ∈ fiberFinset φ α, ∑ y₂ ∈ fiberFinset φ α,
            zmod2SignInt (h y₁ + h y₂) *
              ∑ β : Fin (m + k) → ZMod 2, zmod2SignInt (dotProduct (y₁ + y₂) β) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ y₁ ∈ fiberFinset φ α, ∑ y₂ ∈ fiberFinset φ α,
            if y₂ = y₁ then (2 : ℤ) ^ (m + k) else 0 := by
            refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
            rw [sum_zmod2SignInt_dotProduct]
            have heq : (y₁ + y₂ = 0) ↔ (y₂ = y₁) :=
              ⟨fun h0 ↦ (eq_of_add_eq_zero_zmod2 h0).symm, fun h0 ↦ h0 ▸ add_self_zmod2 y₁⟩
            by_cases hy : y₂ = y₁
            · subst hy
              simp [add_self_zmod2]
            · have hne : y₁ + y₂ ≠ 0 := mt heq.mp hy
              simp [hy, hne]
      _ = (2 : ℤ) ^ (m + k) * (fiberFinset φ α).card := by
            have hinner : ∀ y₁ ∈ fiberFinset φ α,
                (∑ y₂ ∈ fiberFinset φ α, if y₂ = y₁ then (2 : ℤ) ^ (m + k) else 0) =
                  (2 : ℤ) ^ (m + k) := fun y₁ hy₁ ↦ by
              simp [hy₁]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hconst :
      (∑ β : Fin (m + k) → ZMod 2,
        (∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)) ^ 2) =
      (2 : ℤ) ^ (m + k) * (2 ^ (2 * k) : ℕ) := by
    have hsq : ∀ β : Fin (m + k) → ZMod 2,
        (∑ y ∈ fiberFinset φ α, zmod2SignInt (h y + dotProduct β y)) ^ 2 =
          ((2 ^ (2 * k) : ℕ) : ℤ) := by
      intro β
      rw [← sq_abs, hw α β, ← pow_mul, mul_comm k 2]
      norm_cast
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  have hinj := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (m + k) ≠ 0)
    (hparseval.symm.trans hconst)
  exact Int.ofNat.inj hinj

/-- Carlet's characterization of the completed generalized Maiorana–McFarland class
$\mathcal{GMM}_{m+k}^\#$ ($k \le m$): $f : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ belongs to
$\mathcal{GMM}_{m+k}^\#$ if and only if $f$ admits an $(m - k)$-dimensional $\mathcal{M}$-subspace
$E \le \mathbb{F}_2^{2m}$. -/
theorem carlet_mem_gmmCompletedClass_iff {m k : ℕ} (hk : k ≤ m)
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    f ∈ gmmCompletedClass m k ↔
      ∃ E : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) E = m - k ∧ IsMSubspace f E :=
  mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq hk f

/-! ### Almost Maiorana–McFarland Forms ($\mathcal{GMM}_{m+1}$) and Fiber Weights -/

/-- Boolean function $f(x, y) = x \cdot \phi(y) + h(y)$ in the strict almost Maiorana–McFarland
class $\mathcal{GMM}_{m+1}$ on $\mathbb{F}_2^{2m} \simeq \mathbb{F}_2^{m-1} \times
\mathbb{F}_2^{m+1}$ ($1 \le m$). -/
def almostMMForm {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
  evenMMForm hm φ h

lemma almostMMForm_def {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    almostMMForm hm φ h = evenMMForm hm φ h := by rfl

@[simp, grind =] lemma almostMMForm_evenBlockEquiv {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (x : Fin (m - 1) → ZMod 2) (y : Fin (m + 1) → ZMod 2) :
    almostMMForm hm φ h (evenBlockEquiv m 1 hm (x, y)) = dotProduct x (φ y) + h y := by
  rw [almostMMForm_def, evenMMForm_evenBlockEquiv]

theorem almostMMForm_mem_gmmClass {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    almostMMForm hm φ h ∈ gmmClass m 1 :=
  (mem_gmmClass_iff hm).mpr ⟨φ, h, rfl⟩

theorem walshHadamardInt_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2) :
    walshHadamardInt (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (a, b)) =
      (2 : ℤ) ^ (m - 1) * ∑ y ∈ fiberFinset φ a, zmod2SignInt (h y + dotProduct b y) := by
  rw [almostMMForm_def, walshHadamardInt_evenMMForm, fiberFinset_def]

theorem secondDeriv_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a₁ b₁ x : Fin (m - 1) → ZMod 2) (a₂ b₂ y : Fin (m + 1) → ZMod 2) :
    secondDeriv (evenBlockEquiv m 1 hm (a₁, a₂)) (evenBlockEquiv m 1 hm (b₁, b₂))
        (almostMMForm hm φ h) (evenBlockEquiv m 1 hm (x, y)) =
      dotProduct x (secondDeriv a₂ b₂ φ y) +
        dotProduct a₁ (firstDeriv b₂ φ (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ φ (y + b₂)) +
        secondDeriv a₂ b₂ h y := by
  rw [almostMMForm_def, secondDeriv_evenMMForm]

theorem isMSubspace_canonical_almostMMForm {m : ℕ} (hm : 1 ≤ m)
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2))
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    IsMSubspace (almostMMForm hm φ h) (canonicalEvenMSubspace m 1 hm) := by
  rw [almostMMForm_def]
  exact isMSubspace_canonicalEvenMSubspace_evenMMForm hm φ h

/-- Hamming weight $|\{y \in \phi^{-1}(b) \mid h(y) = 1\}|$ of the restriction of $h : \alpha \to
\mathbb{F}_2$ to the fiber $\phi^{-1}(b)$. -/
def fiberWeight {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) (h : α → ZMod 2) (b : β) :
    ℕ :=
  ((fiberFinset φ b).filter (fun y ↦ h y = 1)).card

lemma fiberWeight_def {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) (h : α → ZMod 2) (b : β) :
    fiberWeight φ h b = ((fiberFinset φ b).filter (fun y ↦ h y = 1)).card := by rfl

lemma sum_zmod2_eq_one_iff_odd_card_filter {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    (∑ y ∈ s, g y) = 1 ↔ Odd ((s.filter (fun y ↦ g y = 1)).card) := by
  classical
  have hsum : (∑ y ∈ s, g y) = ((s.filter (fun y ↦ g y = 1)).card : ZMod 2) := by
    calc
      (∑ y ∈ s, g y) = ∑ y ∈ s, if g y = 1 then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases zmod2_eq_zero_or_one (g y) with hg0 | hg0 <;> simp [hg0]
      _ = ((s.filter (fun y ↦ g y = 1)).card : ZMod 2) := by
        rw [Finset.sum_boole]
  rw [hsum, ZMod.natCast_eq_one_iff_odd]

lemma sum_zmod2SignInt_eq_card_sub_two_mul {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    (∑ y ∈ s, zmod2SignInt (g y)) =
      (s.card : ℤ) - 2 * ((s.filter (fun y ↦ g y = 1)).card : ℤ) := by
  classical
  have hunion : s = s.filter (fun y ↦ g y = 0) ∪ s.filter (fun y ↦ g y = 1) := by
    ext y; rcases zmod2_eq_zero_or_one (g y) with hy | hy <;> simp [hy]
  have hdisj : Disjoint (s.filter (fun y ↦ g y = 0)) (s.filter (fun y ↦ g y = 1)) := by
    rw [Finset.disjoint_left]; intro y hy0 hy1
    exact zero_ne_one ((Finset.mem_filter.mp hy0).2.symm.trans (Finset.mem_filter.mp hy1).2)
  have hpart : s.card = (s.filter (fun y ↦ g y = 0)).card + (s.filter (fun y ↦ g y = 1)).card := by
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have h0 : ∑ y ∈ s.filter (fun y ↦ g y = 0), zmod2SignInt (g y) =
      ((s.filter (fun y ↦ g y = 0)).card : ℤ) := by
    have : ∀ y ∈ s.filter (fun y ↦ g y = 0), zmod2SignInt (g y) = 1 := fun y hy ↦ by
      rw [(Finset.mem_filter.mp hy).2, zmod2SignInt_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ y ∈ s.filter (fun y ↦ g y = 1), zmod2SignInt (g y) =
      -((s.filter (fun y ↦ g y = 1)).card : ℤ) := by
    have : ∀ y ∈ s.filter (fun y ↦ g y = 1), zmod2SignInt (g y) = -1 := fun y hy ↦ by
      rw [(Finset.mem_filter.mp hy).2, zmod2SignInt_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj, h0, h1]
  omega

/-- Predicate asserting that for every $b \in \beta$, the restriction of $h$ to the fiber
$\phi^{-1}(b)$ has odd Hamming weight. -/
def HasOddFiberWeights {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) (h : α → ZMod 2) : Prop :=
  ∀ b : β, Odd (fiberWeight φ h b)

lemma hasOddFiberWeights_def {α β : Type*} [Fintype α] [DecidableEq β]
    (φ : α → β) (h : α → ZMod 2) :
    HasOddFiberWeights φ h = ∀ b : β, Odd (fiberWeight φ h b) := by rfl

@[simp, grind =] lemma hasOddFiberWeights_iff {α β : Type*} [Fintype α] [DecidableEq β]
    {φ : α → β} {h : α → ZMod 2} :
    HasOddFiberWeights φ h ↔ ∀ b : β, Odd (fiberWeight φ h b) := by rfl

theorem hasOddFiberWeights_iff_sum_eq_one {α β : Type*} [Fintype α] [DecidableEq β]
    {φ : α → β} {h : α → ZMod 2} :
    HasOddFiberWeights φ h ↔ ∀ b : β, (∑ y ∈ fiberFinset φ b, h y) = 1 := by
  simp_rw [hasOddFiberWeights_iff, fiberWeight_def, ← sum_zmod2_eq_one_iff_odd_card_filter]

theorem sum_fiberWeight_eq_card_filter_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (h : α → ZMod 2) :
    (∑ b : β, fiberWeight φ h b) = (Finset.univ.filter (fun y : α ↦ h y = 1)).card := by
  have h1 : ∀ b : β, fiberWeight φ h b = ∑ y ∈ fiberFinset φ b, if h y = 1 then 1 else 0 := by
    intro b; rw [fiberWeight_def, Finset.sum_boole]; norm_cast
  simp_rw [h1]
  rw [sum_fiberFinset_eq_sum_univ, Finset.sum_boole]
  norm_cast

/-! ### Two-Dimensional Affine Subspaces over $\mathbb{F}_2$ and Partition Classes -/

/-- A subset $S \subseteq V$ of an $\mathbb{F}_2$-vector space $V$ is a $2$-dimensional affine
subspace (a $2$-flat) if $S$ is the carrier of a nonempty `AffineSubspace (ZMod 2) V` whose
direction submodule has $\mathbb{F}_2$-dimension $2$. -/
def IsTwoDimAffineFlat {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (S : Set V) : Prop :=
  ∃ A : AffineSubspace (ZMod 2) V,
    (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 2

lemma isTwoDimAffineFlat_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (S : Set V) :
    IsTwoDimAffineFlat S = ∃ A : AffineSubspace (ZMod 2) V,
      (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 2 := by rfl

@[simp, grind =] lemma isTwoDimAffineFlat_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} :
    IsTwoDimAffineFlat S ↔ ∃ A : AffineSubspace (ZMod 2) V,
      (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 2 := by rfl

/-- Translation invariance along a difference vector of a $2$-dimensional affine flat over
$\mathbb{F}_2$: if $S$ is a $2$-flat containing $w$ and $w + v$, then $y + v \in S$ for every
$y \in S$. -/
theorem add_mem_of_isTwoDimAffineFlat {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} (hS : IsTwoDimAffineFlat S) {w v y : V}
    (hw : w ∈ S) (hwv : w + v ∈ S) (hy : y ∈ S) :
    y + v ∈ S := by
  rcases isTwoDimAffineFlat_iff.mp hS with ⟨A, rfl, _, _⟩
  have hv_dir : v ∈ A.direction := by
    have hsub : (w + v) -ᵥ w ∈ A.direction := A.vsub_mem_direction hwv hw
    simpa [vsub_eq_sub, add_sub_cancel_left] using hsub
  have hy' : v +ᵥ y ∈ A := AffineSubspace.vadd_mem_of_mem_direction hv_dir hy
  simpa [vadd_eq_add, add_comm] using hy'

/-- Four-point zero-sum characterization of $2$-dimensional affine flats over $\mathbb{F}_2$: for a
finite subset $F \subseteq V$ of an $\mathbb{F}_2$-vector space, $(F : \mathrm{Set}\ V)$ is a
$2$-dimensional affine subspace if and only if $|F| = 4$ and $\sum_{y \in F} y = 0$. -/
theorem isTwoDimAffineFlat_coe_finset_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (F : Finset V) :
    IsTwoDimAffineFlat (F : Set V) ↔ F.card = 4 ∧ ∑ y ∈ F, y = 0 := by
  classical
  constructor
  · rintro ⟨A, hAeq, ⟨p, hpA⟩, hdim⟩
    let W : Submodule (ZMod 2) V := A.direction
    have hfinW : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by dsimp [W]; omega)
    let b := Module.finBasisOfFinrankEq (ZMod 2) W hdim
    let u : V := (b 0 : W)
    let v : V := (b 1 : W)
    have hu0 : u ≠ 0 := by
      intro h0
      exact b.ne_zero 0 (Subtype.ext h0)
    have hv0 : v ≠ 0 := by
      intro h0
      exact b.ne_zero 1 (Subtype.ext h0)
    have huv : u ≠ v := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := b.injective (Subtype.ext heq)
      exact Fin.zero_ne_one h01
    have hW_mem : ∀ w : V, w ∈ W ↔ w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
      intro w
      constructor
      · intro hw
        let c := b.repr ⟨w, hw⟩
        have hbw : (⟨w, hw⟩ : W) = c 0 • b 0 + c 1 • b 1 := by
          have hrepr := (b.sum_repr ⟨w, hw⟩).symm
          rwa [Fin.sum_univ_two] at hrepr
        have hvw : w = c 0 • u + c 1 • v := congrArg Subtype.val hbw
        rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
          rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
          simp [hvw, hc0, hc1]
      · rintro (rfl | rfl | rfl | rfl)
        · exact W.zero_mem
        · exact (b 0).2
        · exact (b 1).2
        · exact W.add_mem (b 0).2 (b 1).2
    have hF_eq : F = {p, p + u, p + v, p + u + v} := by
      ext x
      have hx_iff : x ∈ F ↔ x ∈ (A : Set V) := by
        rw [← Finset.mem_coe, hAeq]
      rw [hx_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hxA
        have hxW : x - p ∈ W := by
          simpa [W, vsub_eq_sub] using A.vsub_mem_direction hxA hpA
        rw [sub_eq_add_zmod2] at hxW
        rcases (hW_mem (x + p)).mp hxW with h0 | hu | hv | huv'
        · left; exact eq_of_add_eq_zero_zmod2 h0
        · right; left
          calc x = (x + p) + p := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = p + u := by rw [hu, add_comm]
        · right; right; left
          calc x = (x + p) + p := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = p + v := by rw [hv, add_comm]
        · right; right; right
          calc x = (x + p) + p := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = p + u + v := by rw [huv']; abel
      · rintro (rfl | rfl | rfl | rfl)
        · exact hpA
        · simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction (b 0).2 hpA
        · simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction (b 1).2 hpA
        · have huvW : u + v ∈ W := W.add_mem (b 0).2 (b 1).2
          have := AffineSubspace.vadd_mem_of_mem_direction huvW hpA
          simpa [vadd_eq_add, add_comm, add_left_comm, add_assoc] using this
    have hp_not1 : p ∉ ({p + u, p + v, p + u + v} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ hu0 ?_, fun h ↦ hv0 ?_, fun h ↦ huv ?_⟩
      · exact add_left_cancel (a := p) (by simpa using h.symm)
      · exact add_left_cancel (a := p) (by simpa using h.symm)
      · have h0 : u + v = 0 :=
          add_left_cancel (a := p) (by simpa [add_assoc] using h.symm)
        exact eq_of_add_eq_zero_zmod2 h0
    have hpu_not2 : p + u ∉ ({p + v, p + u + v} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ huv (add_left_cancel h), fun h ↦ hv0 ?_⟩
      have := add_left_cancel (a := p + u) (b := 0) (c := v)
        (by simpa [add_assoc] using h)
      exact this.symm
    have hpv_ne : p + v ≠ p + u + v := by
      intro h
      apply hu0
      have h1 : (p + v) + 0 = (p + v) + u := by
        rw [add_zero]; calc p + v = p + u + v := h
          _ = (p + v) + u := by abel
      exact (add_left_cancel h1).symm
    rw [hF_eq]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not1, Finset.card_insert_of_notMem hpu_not2,
        Finset.card_pair hpv_ne]
    · rw [Finset.sum_insert hp_not1, Finset.sum_insert hpu_not2, Finset.sum_pair hpv_ne]
      calc p + ((p + u) + ((p + v) + (p + u + v)))
          = (p + p) + (p + p) + (u + u) + (v + v) := by abel
        _ = 0 := by simp [add_self_zmod2]
  · rintro ⟨hcard, hsum⟩
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₁, hy₁⟩ := hne
    have hcard3 : (F.erase y₁).card = 3 := by rw [Finset.card_erase_of_mem hy₁, hcard]
    obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase y₁).card)
    have hcard2 : ((F.erase y₁).erase y₂).card = 2 := by
      rw [Finset.card_erase_of_mem hy₂, hcard3]
    obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase y₁).erase y₂).card)
    have hcard1 : (((F.erase y₁).erase y₂).erase y₃).card = 1 := by
      rw [Finset.card_erase_of_mem hy₃, hcard2]
    obtain ⟨y₄, hy₄_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy₂_ne₁ : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have hy₂F : y₂ ∈ F := (Finset.mem_erase.mp hy₂).2
    have hy₃_ne₂ : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
    have hy₃_er₁ : y₃ ∈ F.erase y₁ := (Finset.mem_erase.mp hy₃).2
    have hy₃_ne₁ : y₃ ≠ y₁ := (Finset.mem_erase.mp hy₃_er₁).1
    have hy₃F : y₃ ∈ F := (Finset.mem_erase.mp hy₃_er₁).2
    have hy₄_mem : y₄ ∈ ((F.erase y₁).erase y₂).erase y₃ := hy₄_eq ▸ Finset.mem_singleton_self y₄
    have hy₄_ne₃ : y₄ ≠ y₃ := (Finset.mem_erase.mp hy₄_mem).1
    have hy₄_er₂ : y₄ ∈ (F.erase y₁).erase y₂ := (Finset.mem_erase.mp hy₄_mem).2
    have hy₄_ne₂ : y₄ ≠ y₂ := (Finset.mem_erase.mp hy₄_er₂).1
    have hy₄_er₁ : y₄ ∈ F.erase y₁ := (Finset.mem_erase.mp hy₄_er₂).2
    have hy₄_ne₁ : y₄ ≠ y₁ := (Finset.mem_erase.mp hy₄_er₁).1
    have hy₄F : y₄ ∈ F := (Finset.mem_erase.mp hy₄_er₁).2
    have hF_list : F = {y₁, y₂, y₃, y₄} := by
      ext z
      constructor
      · intro hz
        by_cases h1 : z = y₁
        · simp [h1]
        by_cases h2 : z = y₂
        · simp [h2]
        by_cases h3 : z = y₃
        · simp [h3]
        have hz4 : z ∈ (((F.erase y₁).erase y₂).erase y₃) := by
          simp [Finset.mem_erase, h1, h2, h3, hz]
        rw [hy₄_eq, Finset.mem_singleton] at hz4
        simp [hz4]
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy₁
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy₂F
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hy₃F
        rw [Finset.mem_singleton] at hz; subst hz; exact hy₄F
    have hsum4 : y₁ + y₂ + y₃ + y₄ = 0 := by
      rw [hF_list] at hsum
      rw [Finset.sum_insert (by simp [hy₂_ne₁.symm, hy₃_ne₁.symm, hy₄_ne₁.symm]),
        Finset.sum_insert (by simp [hy₃_ne₂.symm, hy₄_ne₂.symm]),
        Finset.sum_pair hy₄_ne₃.symm] at hsum
      simpa [add_assoc] using hsum
    let u := y₂ + y₁
    let v := y₃ + y₁
    have hu0 : u ≠ 0 := fun h ↦ hy₂_ne₁ (eq_of_add_eq_zero_zmod2 h)
    have hv0 : v ≠ 0 := fun h ↦ hy₃_ne₁ (eq_of_add_eq_zero_zmod2 h)
    have huv : u ≠ v := fun h ↦ hy₃_ne₂ (by
      have := congrArg (· + y₁) h
      simpa [u, v, add_assoc, add_self_zmod2] using this.symm)
    have hli : LinearIndependent (ZMod 2) ![u, v] :=
      linearIndependent_pair_zmod2_iff.mpr ⟨hu0, hv0, huv⟩
    let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range ![u, v])
    have hdimW : Module.finrank (ZMod 2) W = 2 := by
      simpa [W, Fintype.card_fin] using finrank_span_eq_card hli
    let A : AffineSubspace (ZMod 2) V := AffineSubspace.mk' y₁ W
    rw [isTwoDimAffineFlat_iff]
    refine ⟨A, ?_, ⟨y₁, AffineSubspace.self_mem_mk' y₁ W⟩, ?_⟩
    · ext z
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2, hF_list]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hy₄_val : y₄ = y₁ + u + v := by
        have h1 : y₁ + u + v = y₁ + y₂ + y₃ := by
          calc y₁ + (y₂ + y₁) + (y₃ + y₁)
              = (y₁ + y₁) + y₁ + y₂ + y₃ := by abel
            _ = y₁ + y₂ + y₃ := by rw [add_self_zmod2, zero_add]
        rw [h1]
        exact (eq_of_add_eq_zero_zmod2 hsum4).symm
      have hW_mem : ∀ w : V, w ∈ W ↔ w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
        intro w
        constructor
        · intro hw
          rw [Submodule.mem_span_range_iff_exists_fun] at hw
          rcases hw with ⟨c, rfl⟩
          rw [Fin.sum_univ_two]
          rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
            rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
            simp [hc0, hc1]
        · rintro (rfl | rfl | rfl | rfl)
          · exact W.zero_mem
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
          · exact W.add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
      rw [hW_mem]
      constructor
      · intro hz
        rcases hz with h0 | hu | hv | huv'
        · left; exact eq_of_add_eq_zero_zmod2 h0
        · right; left
          calc z = (z + y₁) + y₁ := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = y₂ := by rw [hu]; dsimp [u]; rw [add_assoc, add_self_zmod2, add_zero]
        · right; right; left
          calc z = (z + y₁) + y₁ := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = y₃ := by rw [hv]; dsimp [v]; rw [add_assoc, add_self_zmod2, add_zero]
        · right; right; right
          rw [hy₄_val]
          calc z = (z + y₁) + y₁ := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = y₁ + u + v := by rw [huv']; abel
      · rintro (rfl | rfl | rfl | rfl)
        · left; exact add_self_zmod2 _
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right
          rw [hy₄_val]
          calc (y₁ + u + v) + y₁
              = (y₁ + y₁) + (u + v) := by abel
            _ = u + v := by rw [add_self_zmod2, zero_add]
    · dsimp [A]
      rw [AffineSubspace.direction_mk']
      exact hdimW

/-- A vectorial mapping $\phi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ induces a partition of
$\mathbb{F}_2^p$ into $2$-dimensional affine subspaces if every fiber $\phi^{-1}(a)$ ($a \in
\mathbb{F}_2^q$) is a $2$-dimensional affine subspace of $\mathbb{F}_2^p$. -/
def IsTwoFlatPartition {p q : ℕ} (φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) : Prop :=
  ∀ a : Fin q → ZMod 2, IsTwoDimAffineFlat {y : Fin p → ZMod 2 | φ y = a}

lemma isTwoFlatPartition_def {p q : ℕ} (φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    IsTwoFlatPartition φ =
      ∀ a : Fin q → ZMod 2, IsTwoDimAffineFlat {y : Fin p → ZMod 2 | φ y = a} := by rfl

@[simp, grind =] lemma isTwoFlatPartition_iff {p q : ℕ}
    {φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)} :
    IsTwoFlatPartition φ ↔
      ∀ a : Fin q → ZMod 2, IsTwoDimAffineFlat {y : Fin p → ZMod 2 | φ y = a} := by rfl

theorem isTwoFlatPartition_iff_card_four_and_sum_zero {p q : ℕ}
    {φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)} :
    IsTwoFlatPartition φ ↔
      ∀ a : Fin q → ZMod 2, (fiberFinset φ a).card = 4 ∧ ∑ y ∈ fiberFinset φ a, y = 0 := by
  simp_rw [isTwoFlatPartition_iff, ← coe_fiberFinset φ, isTwoDimAffineFlat_coe_finset_iff]

theorem isRegularFiber_four_of_isTwoFlatPartition {p q : ℕ}
    {φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)} (hφ : IsTwoFlatPartition φ) :
    IsRegularFiber 4 φ :=
  isRegularFiber_iff_card_fiberFinset.mpr fun a ↦
    (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1

/-- A $2$-flat fiber partition $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$ of
$\mathbb{F}_2^{m+1}$ is *non-proper* if there exists a nonzero vector $v \in \mathbb{F}_2^{m+1}$
such that for every $z \in \mathbb{F}_2^{m-1}$, there exists $w_z \in \phi^{-1}(z)$ with
$v \in w_z + \phi^{-1}(z)$. -/
def IsNonProperTwoFlatPartition {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) : Prop :=
  IsTwoFlatPartition φ ∧
    ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧
      ∀ z : Fin (m - 1) → ZMod 2,
        ∃ w ∈ {y : Fin (m + 1) → ZMod 2 | φ y = z},
          v ∈ (w + ·) '' {y : Fin (m + 1) → ZMod 2 | φ y = z}

lemma isNonProperTwoFlatPartition_def {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) :
    IsNonProperTwoFlatPartition φ =
      (IsTwoFlatPartition φ ∧
        ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧
          ∀ z : Fin (m - 1) → ZMod 2,
            ∃ w ∈ {y : Fin (m + 1) → ZMod 2 | φ y = z},
              v ∈ (w + ·) '' {y : Fin (m + 1) → ZMod 2 | φ y = z}) := by rfl

theorem isNonProperTwoFlatPartition_iff_exists_shift {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)} :
    IsNonProperTwoFlatPartition φ ↔
      IsTwoFlatPartition φ ∧
        ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧
          ∀ z : Fin (m - 1) → ZMod 2, ∃ w : Fin (m + 1) → ZMod 2, φ w = z ∧ φ (w + v) = z := by
  rw [isNonProperTwoFlatPartition_def]
  refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    forall_congr' fun z ↦ ?_
  constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    refine ⟨w, hw, ?_⟩
    have hwu : w + (w + u) = u := by rw [← add_assoc, add_self_zmod2, zero_add]
    rw [hwu]
    exact hu
  · rintro ⟨w, hw, hwv⟩
    refine ⟨w, hw, w + v, hwv, ?_⟩
    change w + (w + v) = v
    rw [← add_assoc, add_self_zmod2, zero_add]

theorem isNonProperTwoFlatPartition_iff_exists_period {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)} :
    IsNonProperTwoFlatPartition φ ↔
      IsTwoFlatPartition φ ∧
        ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧ ∀ y : Fin (m + 1) → ZMod 2, φ (y + v) = φ y := by
  rw [isNonProperTwoFlatPartition_iff_exists_shift]
  refine and_congr_right fun hpart ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall y
    rcases hall (φ y) with ⟨w, hw, hwv⟩
    exact add_mem_of_isTwoDimAffineFlat (hpart (φ y)) hw hwv rfl
  · intro hper z
    have hcard := (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hpart z).1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (fiberFinset φ z).card)
    have hwz : φ w = z := mem_fiberFinset_iff.mp hw
    exact ⟨w, hwz, (hper w).trans hwz⟩

/-- A $2$-flat fiber partition $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$ of
$\mathbb{F}_2^{m+1}$ is *proper* if it is a $2$-flat partition that is not non-proper. -/
def IsProperTwoFlatPartition {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) : Prop :=
  IsTwoFlatPartition φ ∧ ¬ IsNonProperTwoFlatPartition φ

lemma isProperTwoFlatPartition_def {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) :
    IsProperTwoFlatPartition φ = (IsTwoFlatPartition φ ∧ ¬ IsNonProperTwoFlatPartition φ) := by rfl

@[simp, grind =] lemma isProperTwoFlatPartition_iff {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)} :
    IsProperTwoFlatPartition φ ↔ IsTwoFlatPartition φ ∧ ¬ IsNonProperTwoFlatPartition φ := by rfl

theorem isProperTwoFlatPartition_iff_forall_ne_zero {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)} :
    IsProperTwoFlatPartition φ ↔
      IsTwoFlatPartition φ ∧
        ∀ v : Fin (m + 1) → ZMod 2, v ≠ 0 → ∃ y : Fin (m + 1) → ZMod 2, φ (y + v) ≠ φ y := by
  rw [isProperTwoFlatPartition_iff, isNonProperTwoFlatPartition_iff_exists_period]
  refine and_congr_right fun hpart ↦ ?_
  constructor
  · intro hnot v hv0
    by_contra! hall
    exact hnot ⟨hpart, v, hv0, hall⟩
  · rintro hall ⟨_, v, hv0, hper⟩
    rcases hall v hv0 with ⟨y, hne⟩
    exact hne (hper y)

/-- A $2$-flat fiber partition $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$ of
$\mathbb{F}_2^{m+1}$ is *trivial* if there exists a single $2$-dimensional linear subspace
$W \le \mathbb{F}_2^{m+1}$ whose cosets $\{c + W \mid c \in \mathbb{F}_2^{m+1}\}$ coincide with the
fiber collection $\{\phi^{-1}(a) \mid a \in \mathbb{F}_2^{m-1}\}$. -/
def IsTrivialTwoFlatPartition {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) : Prop :=
  ∃ W : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2),
    Module.finrank (ZMod 2) W = 2 ∧
      Set.range (fun a : Fin (m - 1) → ZMod 2 ↦ {y : Fin (m + 1) → ZMod 2 | φ y = a}) =
        Set.range (fun c : Fin (m + 1) → ZMod 2 ↦ (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2)))

lemma isTrivialTwoFlatPartition_def {m : ℕ}
    (φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)) :
    IsTrivialTwoFlatPartition φ =
      ∃ W : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2),
        Module.finrank (ZMod 2) W = 2 ∧
          Set.range (fun a : Fin (m - 1) → ZMod 2 ↦ {y : Fin (m + 1) → ZMod 2 | φ y = a}) =
            Set.range (fun c : Fin (m + 1) → ZMod 2 ↦
              (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2))) := by rfl

end Papers.arxiv_2508_14265
