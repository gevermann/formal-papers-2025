module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200v2,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import Mathlib.Analysis.LocallyConvex.Bounded

/-!
# Order, Relative Uniform, and Collective Convergences in Ordered Vector Spaces

Foundational convergence notions for nets and families of nets in ordered real vector spaces
(OVSs) and topological vector spaces (TVSs):

- Order convergence (`OrderTendsto`) and relative uniform convergence (`RuTendsto`) for nets in an
  ordered real vector space `X`, together with sequential (`σ`) specializations (`SeqOrderTendsto`,
  `SeqRuTendsto`) and universe-polymorphic net bridges (`OrderTendsto.of_net`,
  `OrderTendsto.exists_net`).
- Collective relative uniform convergence (`CollRuTendsto`), collective order convergence
  (`CollOrderTendsto`), and collective topological convergence (`CollTopTendsto`) for indexed
  families of nets `x : B → A → X`.
- Archimedean ordered real vector spaces (`IsArchimedeanOVS`), proving that `n⁻¹ • u ↓ 0` for
  every `u ≥ 0`, that closedness of the positive cone in a normed space implies `IsArchimedeanOVS`,
  and that relative uniform convergence implies order convergence in any Archimedean OVS.

## Main declarations

- `OrderTendsto`, `OrderTendsto.of_net`, `OrderTendsto.exists_net`
- `RuTendsto`, `RuTendsto.of_forall_nat`
- `CollRuTendsto`, `CollOrderTendsto`, `CollTopTendsto`
- `SeqOrderTendsto`, `SeqRuTendsto`, `CollSeqRuTendsto`, `CollSeqOrderTendsto`, `CollSeqTopTendsto`
- `IsArchimedeanOVS`, `IsArchimedeanOVS.tendstoDown_nat_inv_smul`,
  `IsArchimedeanOVS.orderTendsto_of_ruTendsto`, `IsArchimedeanOVS.of_isClosed_nonneg`

## Source correspondence

- Section 1 (`autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 69–80 & 112–128): order convergence,
  relative uniform convergence, collective `ru`-, `o`-, and `τ`-convergence, and sequential
  counterparts.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02200

open Filter PaperLib Topology

/-! ### Net Order Convergence and Relative Uniform Convergence in an OVS -/

section SingleNet

variable {A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X]

/-- Order convergence of a net `x : A → X` to `a` (`x_α →^o a`) in an ordered vector space: there
exists a nonempty downward-directed subset `S ⊆ X` with `inf S = 0` such that for every `s ∈ S`,
eventually `-s ≤ x α - a` and `x α - a ≤ s`. -/
def OrderTendsto (x : A → X) (a : X) : Prop :=
  ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
    ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, -s ≤ x α - a ∧ x α - a ≤ s

theorem orderTendsto_def (x : A → X) (a : X) :
    OrderTendsto x a =
      (∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, -s ≤ x α - a ∧ x α - a ≤ s) := by
  unfold OrderTendsto; rfl

@[simp, grind =]
theorem orderTendsto_iff {x : A → X} {a : X} :
    OrderTendsto x a ↔
      ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, -s ≤ x α - a ∧ x α - a ≤ s := by
  unfold OrderTendsto; exact Iff.rfl

/-- Any nonempty directed net `g : B → X` in an arbitrary universe decreasing to `0` that
eventually sandwiches `x α - a` witnesses `OrderTendsto x a`. -/
theorem OrderTendsto.of_net {B : Type*} [Preorder B] [IsDirected B (· ≤ ·)] [Nonempty B]
    {x : A → X} {a : X} {g : B → X} (hg : VectorLattice.TendstoDown g 0)
    (hdom : ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, -(g β) ≤ x α - a ∧ x α - a ≤ g β) :
    OrderTendsto x a := by
  refine ⟨Set.range g, Set.range_nonempty g, ?_, hg.isGLB, ?_⟩
  · rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩
    obtain ⟨β₃, h₁, h₂⟩ := exists_ge_ge β₁ β₂
    exact ⟨g β₃, ⟨β₃, rfl⟩, hg.antitone h₁, hg.antitone h₂⟩
  · rintro _ ⟨β, rfl⟩
    exact hdom β

end SingleNet

/-- Conversely, `OrderTendsto x a` yields a nonempty directed net `g : B → X` decreasing to `0`
that eventually sandwiches `x α - a`. -/
theorem OrderTendsto.exists_net.{u, v} {A : Type u} {X : Type v} [Preorder A]
    [AddCommGroup X] [PartialOrder X] {x : A → X} {a : X} (hx : OrderTendsto x a) :
    ∃ (B : Type v) (_ : Preorder B) (_ : IsDirected B (· ≤ ·)) (_ : Nonempty B) (g : B → X),
      VectorLattice.TendstoDown g 0 ∧
        ∀ β : B, ∃ α₀ : A, ∀ α ≥ α₀, -(g β) ≤ x α - a ∧ x α - a ≤ g β := by
  obtain ⟨S, hne, hdir, hglb, hdom⟩ := hx
  have : Nonempty ↥S := hne.to_subtype
  have : IsDirected (↥S)ᵒᵈ (· ≤ ·) := ⟨fun u v ↦ by
    obtain ⟨w, hwS, hwu, hwv⟩ := hdir u.1 u.2 v.1 v.2
    exact ⟨OrderDual.toDual ⟨w, hwS⟩, hwu, hwv⟩⟩
  refine ⟨(↥S)ᵒᵈ, inferInstance, inferInstance, inferInstance, fun s ↦ (OrderDual.ofDual s).1,
    ⟨fun _ _ h ↦ h, ?_⟩, fun s ↦ hdom (OrderDual.ofDual s).1 (OrderDual.ofDual s).2⟩
  have hrange : Set.range (fun s : (↥S)ᵒᵈ ↦ (OrderDual.ofDual s).1) = S := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ (OrderDual.ofDual s).2,
      fun hz ↦ ⟨OrderDual.toDual ⟨z, hz⟩, rfl⟩⟩
  rwa [hrange]

section RuNet

variable {A X : Type*} [Preorder A] [AddCommGroup X] [PartialOrder X]

/-- Relative uniform convergence of a net `x : A → X` to `a` (`x_α →^{ru} a`): there exist `u ≥ 0`
and an increasing sequence `α : ℕ → A` such that `±(x i - a) ≤ (n + 1)⁻¹ • u` for `i ≥ α n`. -/
def RuTendsto [Module ℝ X] (x : A → X) (a : X) : Prop :=
  ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
    ∀ n : ℕ, ∀ i ≥ α n,
      -((1 / ((n : ℝ) + 1)) • u) ≤ x i - a ∧ x i - a ≤ (1 / ((n : ℝ) + 1)) • u

theorem ruTendsto_def [Module ℝ X] (x : A → X) (a : X) :
    RuTendsto x a =
      (∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ i ≥ α n,
          -((1 / ((n : ℝ) + 1)) • u) ≤ x i - a ∧ x i - a ≤ (1 / ((n : ℝ) + 1)) • u) := by
  unfold RuTendsto; rfl

@[simp, grind =]
theorem ruTendsto_iff [Module ℝ X] {x : A → X} {a : X} :
    RuTendsto x a ↔
      ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ i ≥ α n,
          -((1 / ((n : ℝ) + 1)) • u) ≤ x i - a ∧ x i - a ≤ (1 / ((n : ℝ) + 1)) • u := by
  unfold RuTendsto; exact Iff.rfl

/-- In a directed index set `A`, existence of an eventual bound for every `(n + 1)⁻¹ • u`
produces a monotone sequence witnessing `RuTendsto x a`. -/
theorem RuTendsto.of_forall_nat [IsDirected A (· ≤ ·)] [Module ℝ X] {x : A → X} {a u : X}
    (hu : 0 ≤ u)
    (h : ∀ n : ℕ, ∃ α₀ : A, ∀ i ≥ α₀,
      -((1 / ((n : ℝ) + 1)) • u) ≤ x i - a ∧ x i - a ≤ (1 / ((n : ℝ) + 1)) • u) :
    RuTendsto x a := by
  choose β hβ using h
  let α : ℕ → A := Nat.rec (β 0) (fun n prev ↦ Classical.choose (exists_ge_ge prev (β (n + 1))))
  have hmono : Monotone α := monotone_nat_of_le_succ fun n ↦
    (Classical.choose_spec (exists_ge_ge (α n) (β (n + 1)))).1
  have hge : ∀ n : ℕ, β n ≤ α n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ k => exact (Classical.choose_spec (exists_ge_ge (α k) (β (k + 1)))).2
  exact ⟨u, hu, α, hmono, fun n i hi ↦ hβ n i ((hge n).trans hi)⟩

end RuNet

/-! ### Collective Convergences for Families of Nets -/

section CollectiveNet

variable {B A X : Type*} [Preorder A]

/-- Collective relative uniform convergence to `0` (`ℬ →^{c-ru} 0`) for a family of nets
`x : B → A → X`. -/
def CollRuTendsto [AddCommGroup X] [PartialOrder X] [Module ℝ X] (x : B → A → X) : Prop :=
  ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
    ∀ n : ℕ, ∀ i ≥ α n, ∀ b : B,
      -((1 / ((n : ℝ) + 1)) • u) ≤ x b i ∧ x b i ≤ (1 / ((n : ℝ) + 1)) • u

/-- Collective order convergence to `0` (`ℬ →^{c-o} 0`) for a family of nets `x : B → A → X`. -/
def CollOrderTendsto [AddCommGroup X] [PartialOrder X] (x : B → A → X) : Prop :=
  ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
    ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, -s ≤ x b α ∧ x b α ≤ s

/-- Collective topological convergence to `0` (`ℬ →^{c-τ} 0`) for a family of nets
`x : B → A → X` in a topological vector space `X`. -/
def CollTopTendsto [Zero X] [TopologicalSpace X] (x : B → A → X) : Prop :=
  ∀ U ∈ 𝓝 (0 : X), ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, x b α ∈ U

theorem collRuTendsto_def [AddCommGroup X] [PartialOrder X] [Module ℝ X] (x : B → A → X) :
    CollRuTendsto x =
      (∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ i ≥ α n, ∀ b : B,
          -((1 / ((n : ℝ) + 1)) • u) ≤ x b i ∧ x b i ≤ (1 / ((n : ℝ) + 1)) • u) := by
  unfold CollRuTendsto; rfl

@[simp, grind =]
theorem collRuTendsto_iff [AddCommGroup X] [PartialOrder X] [Module ℝ X] {x : B → A → X} :
    CollRuTendsto x ↔
      ∃ u : X, 0 ≤ u ∧ ∃ α : ℕ → A, Monotone α ∧
        ∀ n : ℕ, ∀ i ≥ α n, ∀ b : B,
          -((1 / ((n : ℝ) + 1)) • u) ≤ x b i ∧ x b i ≤ (1 / ((n : ℝ) + 1)) • u := by
  unfold CollRuTendsto; exact Iff.rfl

theorem collOrderTendsto_def [AddCommGroup X] [PartialOrder X] (x : B → A → X) :
    CollOrderTendsto x =
      (∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, -s ≤ x b α ∧ x b α ≤ s) := by
  unfold CollOrderTendsto; rfl

@[simp, grind =]
theorem collOrderTendsto_iff [AddCommGroup X] [PartialOrder X] {x : B → A → X} :
    CollOrderTendsto x ↔
      ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, -s ≤ x b α ∧ x b α ≤ s := by
  unfold CollOrderTendsto; exact Iff.rfl

theorem collTopTendsto_def [Zero X] [TopologicalSpace X] (x : B → A → X) :
    CollTopTendsto x = (∀ U ∈ 𝓝 (0 : X), ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, x b α ∈ U) := by
  unfold CollTopTendsto; rfl

@[simp, grind =]
theorem collTopTendsto_iff [Zero X] [TopologicalSpace X] {x : B → A → X} :
    CollTopTendsto x ↔ ∀ U ∈ 𝓝 (0 : X), ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, x b α ∈ U := by
  unfold CollTopTendsto; exact Iff.rfl

/-- Any nonempty directed net `g : Λ → X` decreasing to `0` that uniformly sandwiches `x b α`
witnesses `CollOrderTendsto x`. -/
theorem CollOrderTendsto.of_net {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    [AddCommGroup X] [PartialOrder X] {x : B → A → X} {g : Λ → X}
    (hg : VectorLattice.TendstoDown g 0)
    (hdom : ∀ β : Λ, ∃ α₀ : A, ∀ α ≥ α₀, ∀ b : B, -(g β) ≤ x b α ∧ x b α ≤ g β) :
    CollOrderTendsto x := by
  refine ⟨Set.range g, Set.range_nonempty g, ?_, hg.isGLB, ?_⟩
  · rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩
    obtain ⟨β₃, h₁, h₂⟩ := exists_ge_ge β₁ β₂
    exact ⟨g β₃, ⟨β₃, rfl⟩, hg.antitone h₁, hg.antitone h₂⟩
  · rintro _ ⟨β, rfl⟩
    exact hdom β

end CollectiveNet

/-! ### Sequential (`σ`) Specializations -/

section Sequential

variable {B X : Type*} [AddCommGroup X] [PartialOrder X]

/-- Sequential order convergence `x_n →^o a` (`ℕ`-indexed). -/
abbrev SeqOrderTendsto (x : ℕ → X) (a : X) : Prop := OrderTendsto x a

/-- Sequential relative uniform convergence `x_n →^{ru} a` (`ℕ`-indexed). -/
abbrev SeqRuTendsto [Module ℝ X] (x : ℕ → X) (a : X) : Prop := RuTendsto x a

/-- Collective sequential relative uniform convergence to `0`. -/
abbrev CollSeqRuTendsto [Module ℝ X] (x : B → ℕ → X) : Prop := CollRuTendsto x

/-- Collective sequential order convergence to `0`. -/
abbrev CollSeqOrderTendsto (x : B → ℕ → X) : Prop := CollOrderTendsto x

/-- Collective sequential topological convergence to `0`. -/
abbrev CollSeqTopTendsto {Y : Type*} [Zero Y] [TopologicalSpace Y] (x : B → ℕ → Y) : Prop :=
  CollTopTendsto x

end Sequential

/-! ### Archimedean Ordered Vector Spaces -/

section ArchimedeanOVS

/-- An ordered additive group `X` is *Archimedean* if `∀ n : ℕ, n • x ≤ y` implies `x ≤ 0`. -/
def IsArchimedeanOVS (X : Type*) [AddCommGroup X] [PartialOrder X] : Prop :=
  ∀ x y : X, (∀ n : ℕ, n • x ≤ y) → x ≤ 0

theorem isArchimedeanOVS_def (X : Type*) [AddCommGroup X] [PartialOrder X] :
    IsArchimedeanOVS X = ∀ x y : X, (∀ n : ℕ, n • x ≤ y) → x ≤ 0 := by
  unfold IsArchimedeanOVS; rfl

@[simp, grind =]
theorem isArchimedeanOVS_iff (X : Type*) [AddCommGroup X] [PartialOrder X] :
    IsArchimedeanOVS X ↔ ∀ x y : X, (∀ n : ℕ, n • x ≤ y) → x ≤ 0 := by
  unfold IsArchimedeanOVS; exact Iff.rfl

/-- In an Archimedean ordered real vector space, `(n + 1)⁻¹ • u ↓ 0` for every `u ≥ 0`. -/
theorem IsArchimedeanOVS.tendstoDown_nat_inv_smul {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    (harch : IsArchimedeanOVS X) {u : X} (hu : 0 ≤ u) :
    VectorLattice.TendstoDown (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • u) 0 := by
  refine ⟨fun m n hmn ↦ ?_, ?_, ?_⟩
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact smul_le_smul_of_nonneg_right (one_div_le_one_div_of_le hm hle) hu
  · rintro _ ⟨n, rfl⟩
    exact smul_nonneg (by positivity) hu
  · intro w hw
    refine harch w u fun n ↦ ?_
    cases n with
    | zero =>
      simpa using hu
    | succ k =>
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hw_k : w ≤ (1 / ((k : ℝ) + 1)) • u := hw ⟨k, rfl⟩
      have hmul := smul_le_smul_of_nonneg_left hw_k hk.le
      rw [smul_smul, mul_one_div_cancel hk.ne', one_smul] at hmul
      have hcast : ((k + 1 : ℕ) • w) = ((k : ℝ) + 1) • w := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rwa [hcast]

/-- In an Archimedean ordered real vector space, every relative-uniformly convergent net is order
convergent (`x_α →^{ru} a ⇒ x_α →^o a`). -/
theorem IsArchimedeanOVS.orderTendsto_of_ruTendsto {A X : Type*} [Preorder A]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    (harch : IsArchimedeanOVS X) {x : A → X} {a : X} (hru : RuTendsto x a) :
    OrderTendsto x a := by
  obtain ⟨u, hu, α, _, hbound⟩ := hru
  exact OrderTendsto.of_net (harch.tendstoDown_nat_inv_smul hu) fun n ↦ ⟨α n, hbound n⟩

/-- Any normed ordered real vector space with a closed positive cone is Archimedean. -/
theorem IsArchimedeanOVS.of_isClosed_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) : IsArchimedeanOVS X := by
  intro x y hxy
  have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • y - x) atTop (𝓝 (-x)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • y) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hdiv.smul_const y
    simpa [sub_eq_add_neg] using h0.sub tendsto_const_nhds
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) • y - x ∈ {z : X | 0 ≤ z} := fun n ↦ by
    rw [Set.mem_ofPred_eq, sub_nonneg]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n + 1 : ℕ) • x) ≤ y := hxy (n + 1)
    have hcast : ((n + 1 : ℕ) • x) = ((n : ℝ) + 1) • x := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [hcast] at hle
    have hmul := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hn.le)
    rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at hmul
    rwa [one_div]
  have hneg : 0 ≤ -x := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  exact neg_nonneg.mp hneg

end ArchimedeanOVS

end Papers.arxiv_2505_02200
