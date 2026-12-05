module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "One-generator skew braces
   and indecomposable set-theoretic solutions to the Yang-Baxter equation", arXiv:2506.12503v1,
   https://arxiv.org/abs/2506.12503v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_12503/README.md.
-/

public import Papers.arxiv_2506_12503.OneGenQCycleSet
public import PaperLib.Algebra.SkewBrace.Subbrace

import Mathlib.Data.Fintype.Order

/-!
# One-Generator Skew Left Braces and $q$-Cycle Sets

This module formalizes Section 1.2 (cycle bases and one-generator skew left braces) and Section 3
(`One-generator skew braces and q-cycle sets`) of Marco Castelli, *One-generator skew braces and
indecomposable set-theoretic solutions to the Yang--Baxter equation*, proving all results under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12503.trivialSkewLeftBrace`,
  `Papers.arxiv_2506_12503.isTrivial_trivialSkewLeftBrace`,
  `Papers.arxiv_2506_12503.zmodSqLeftBrace`: the trivial skew left brace on an additive group
  and the left brace on $\mathbb{Z}/p^2\mathbb{Z}$ with multiplication
  $a \circ b = a + b + p \cdot a \cdot b$.
- `Papers.arxiv_2506_12503.IsCycleBase`, `Papers.arxiv_2506_12503.IsTransitiveCycleBase`,
  `Papers.arxiv_2506_12503.IsCycleBase.toSubQCycleSet`,
  `Papers.arxiv_2506_12503.IsTransitiveCycleBase.toSubQCycleSet`,
  `Papers.arxiv_2506_12503.IsTransitiveCycleBase.isIndecomposable`: cycle bases, transitive
  cycle bases, and indecomposability of transitive cycle bases as sub-$q$-cycle sets.
- `Papers.arxiv_2506_12503.isGeneratorSkewBrace`,
  `Papers.arxiv_2506_12503.isOneGeneratorSkewBrace`, `Papers.arxiv_2506_12503.iterBraceClosure`,
  `Papers.arxiv_2506_12503.iterBraceClosure_mono`,
  `Papers.arxiv_2506_12503.subbrace_closure_singleton_eq_iUnion`: single-element generation of
  finite skew left braces and its inductive union description.
- `Papers.arxiv_2506_12503.addSubgroup_closure_eq_subgroup_closure`,
  `Papers.arxiv_2506_12503.isCycleBase_iff_subgroup_closure`: coincidence of additive and
  multiplicative subgroup closures of sub-$q$-cycle sets in finite skew left braces.
- `Papers.arxiv_2506_12503.isTransitiveCycleBase_orbit_of_generator`,
  `Papers.arxiv_2506_12503.subgroup_closure_qCycleClosure_eq_top`: permutation-group orbit and
  generated sub-$q$-cycle set properties for a single-element generator of a finite skew left brace.
- `Papers.arxiv_2506_12503.oneGenSkewBrace_element_iff`,
  `Papers.arxiv_2506_12503.oneGenSkewBrace_iff_transitiveCycleBase_oneGen`,
  `Papers.arxiv_2506_12503.forall_oneGenSkewBrace_iff_transitiveCycleBase_irreducible`,
  `Papers.arxiv_2506_12503.isOneGeneratorSkewBrace_iff_exists_orbit_oneGen`: characterization of
  single-element generation of finite skew left braces via transitive cycle bases and one-generator
  or irreducible indecomposable sub-$q$-cycle sets.
-/

@[expose] public section

namespace Papers.arxiv_2506_12503

open YangBaxter YangBaxter.QCycleSet SkewLeftBrace

/-! ### 0. Examples 1.7: Trivial Skew Brace and $(\mathbb{Z}/p^2\mathbb{Z}, +, \circ)$ -/

/-- The trivial skew left brace $(G, +, +)$ associated with an additive group $G$
(Example 1.7(1)). -/
abbrev trivialSkewLeftBrace (G : Type*) : Type _ :=
  TrivialSkewLeftBrace G

/-- Every trivial skew left brace satisfies $a \circ b = a + b$ (Example 1.7(1)). -/
theorem isTrivial_trivialSkewLeftBrace (G : Type*) [AddGroup G] :
    SkewLeftBrace.IsTrivial (trivialSkewLeftBrace G) :=
  TrivialSkewLeftBrace.isTrivial

/-- Left brace structure on $\mathbb{Z}/p^2\mathbb{Z}$ given by usual addition and
$a \circ b = a + b + p \cdot a \cdot b$. -/
@[instance_reducible]
def zmodSqLeftBrace (p : ℕ) : LeftBrace (ZMod (p ^ 2)) :=
  have hp2 : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  let mulFn : ZMod (p ^ 2) → ZMod (p ^ 2) → ZMod (p ^ 2) := fun a b ↦
    a + b + (p : ZMod (p ^ 2)) * a * b
  let invFn : ZMod (p ^ 2) → ZMod (p ^ 2) := fun a ↦ -a + (p : ZMod (p ^ 2)) * a * a
  { toAddCommGroup := inferInstance
    toGroup :=
      { mul := mulFn
        mul_assoc := fun a b c ↦ by
          change (a + b + (p : ZMod (p ^ 2)) * a * b) + c +
              (p : ZMod (p ^ 2)) * (a + b + (p : ZMod (p ^ 2)) * a * b) * c =
            a + (b + c + (p : ZMod (p ^ 2)) * b * c) +
              (p : ZMod (p ^ 2)) * a * (b + c + (p : ZMod (p ^ 2)) * b * c)
          ring
        one := 0
        one_mul := fun a ↦ by
          change (0 : ZMod (p ^ 2)) + a + (p : ZMod (p ^ 2)) * 0 * a = a
          ring
        mul_one := fun a ↦ by
          change a + (0 : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * a * 0 = a
          ring
        inv := invFn
        inv_mul_cancel := fun a ↦ by
          change (-a + (p : ZMod (p ^ 2)) * a * a) + a +
              (p : ZMod (p ^ 2)) * (-a + (p : ZMod (p ^ 2)) * a * a) * a = 0
          calc (-a + (p : ZMod (p ^ 2)) * a * a) + a +
                  (p : ZMod (p ^ 2)) * (-a + (p : ZMod (p ^ 2)) * a * a) * a
              = ((p : ZMod (p ^ 2))) ^ 2 * a ^ 3 := by ring
            _ = 0 := by rw [hp2]; ring
        npow := @npowRec _ ⟨0⟩ ⟨mulFn⟩
        npow_zero := fun _ ↦ rfl
        npow_succ := fun _ _ ↦ rfl
        zpow := @zpowRec _ ⟨0⟩ ⟨mulFn⟩ ⟨invFn⟩ (@npowRec _ ⟨0⟩ ⟨mulFn⟩)
        zpow_zero' := fun _ ↦ rfl
        zpow_succ' := fun _ _ ↦ rfl
        zpow_neg' := fun _ _ ↦ rfl
        div := fun a b ↦ mulFn a (invFn b) }
    mul_add_add_self := fun a b c ↦ by
      change (a + (b + c) + (p : ZMod (p ^ 2)) * a * (b + c)) + a =
        (a + b + (p : ZMod (p ^ 2)) * a * b) + (a + c + (p : ZMod (p ^ 2)) * a * c)
      ring }

/-! ### 1. Cycle Bases and Transitive Cycle Bases -/

/-- A subset $X$ of a skew left brace $B$ is a **cycle base** if it is invariant under the
permutation group $\mathcal{G}(B) = \langle \sigma_a, \delta_a \mid a \in B \rangle$ of the
associated $q$-cycle set and additively generates $B$. -/
def IsCycleBase {B : Type*} [SkewLeftBrace B] (X : Set B) : Prop :=
  (∀ g ∈ permGroup B, ∀ x ∈ X, g x ∈ X) ∧ AddSubgroup.closure X = ⊤

theorem isCycleBase_def {B : Type*} [SkewLeftBrace B] (X : Set B) :
    IsCycleBase X =
      ((∀ g ∈ permGroup B, ∀ x ∈ X, g x ∈ X) ∧ AddSubgroup.closure X = ⊤) := rfl

@[simp, grind =]
theorem isCycleBase_iff {B : Type*} [SkewLeftBrace B] (X : Set B) :
    IsCycleBase X ↔
      (∀ g ∈ permGroup B, ∀ x ∈ X, g x ∈ X) ∧ AddSubgroup.closure X = ⊤ := Iff.rfl

/-- A subset $X$ of a skew left brace $B$ is a **transitive cycle base** if it is non-empty,
consists of a single $\mathcal{G}(B)$-orbit, and additively generates $B$. -/
def IsTransitiveCycleBase {B : Type*} [SkewLeftBrace B] (X : Set B) : Prop :=
  X.Nonempty ∧ (∃ x ∈ X, X = MulAction.orbit (permGroup B) x) ∧ AddSubgroup.closure X = ⊤

theorem isTransitiveCycleBase_def {B : Type*} [SkewLeftBrace B] (X : Set B) :
    IsTransitiveCycleBase X =
      (X.Nonempty ∧ (∃ x ∈ X, X = MulAction.orbit (permGroup B) x) ∧
        AddSubgroup.closure X = ⊤) := rfl

@[simp, grind =]
theorem isTransitiveCycleBase_iff {B : Type*} [SkewLeftBrace B] (X : Set B) :
    IsTransitiveCycleBase X ↔
      X.Nonempty ∧ (∃ x ∈ X, X = MulAction.orbit (permGroup B) x) ∧
        AddSubgroup.closure X = ⊤ := Iff.rfl

/-- Every transitive cycle base of a skew left brace $B$ is a cycle base. -/
theorem IsTransitiveCycleBase.isCycleBase {B : Type*} [SkewLeftBrace B] {X : Set B}
    (hX : IsTransitiveCycleBase X) : IsCycleBase X := by
  obtain ⟨_, ⟨x₀, _, rfl⟩, hadd⟩ := hX
  refine ⟨fun g hg y hy ↦ ?_, hadd⟩
  obtain ⟨h, rfl⟩ := hy
  exact ⟨⟨g, hg⟩ * h, mul_smul ⟨g, hg⟩ h x₀⟩

/-- Every cycle base of a skew left brace $B$ forms a sub-$q$-cycle set of $B$. -/
def IsCycleBase.toSubQCycleSet {B : Type*} [SkewLeftBrace B] {X : Set B}
    (hX : IsCycleBase X) : SubQCycleSet B where
  carrier := X
  sigma_mem' {a b} _ hb := hX.1 (sigma a) (sigma_mem_permGroup B a) b hb
  colon_mem' {a b} _ hb := hX.1 (delta a) (delta_mem_permGroup B a) b hb
  sigma_symm_mem' {a b} _ hb := hX.1 (sigma a)⁻¹ (inv_mem (sigma_mem_permGroup B a)) b hb
  delta_symm_mem' {a b} _ hb := hX.1 (delta a)⁻¹ (inv_mem (delta_mem_permGroup B a)) b hb

/-- Every transitive cycle base of a skew left brace $B$ forms a sub-$q$-cycle set of $B$. -/
def IsTransitiveCycleBase.toSubQCycleSet {B : Type*} [SkewLeftBrace B] {X : Set B}
    (hX : IsTransitiveCycleBase X) : SubQCycleSet B :=
  hX.isCycleBase.toSubQCycleSet

/-! ### 2. One-Generator Skew Left Braces and Inductive Closure -/

/-- An element $x$ of a skew left brace $B$ is a **generator** of $B$ if the subbrace $B(x)$
generated by $\{x\}$ equals $B$. -/
def isGeneratorSkewBrace {B : Type*} [SkewLeftBrace B] (x : B) : Prop :=
  SkewLeftBrace.Subbrace.closure {x} = ⊤

theorem isGeneratorSkewBrace_def {B : Type*} [SkewLeftBrace B] (x : B) :
    isGeneratorSkewBrace x = (SkewLeftBrace.Subbrace.closure {x} = ⊤) := rfl

@[simp, grind =]
theorem isGeneratorSkewBrace_iff {B : Type*} [SkewLeftBrace B] (x : B) :
    isGeneratorSkewBrace x ↔ SkewLeftBrace.Subbrace.closure {x} = ⊤ := Iff.rfl

/-- A skew left brace $B$ is **one-generator** if there exists $x \in B$ with $B = B(x)$. -/
def isOneGeneratorSkewBrace (B : Type*) [SkewLeftBrace B] : Prop :=
  ∃ x : B, isGeneratorSkewBrace x

theorem isOneGeneratorSkewBrace_def (B : Type*) [SkewLeftBrace B] :
    isOneGeneratorSkewBrace B = ∃ x : B, isGeneratorSkewBrace x := rfl

@[simp, grind =]
theorem isOneGeneratorSkewBrace_iff (B : Type*) [SkewLeftBrace B] :
    isOneGeneratorSkewBrace B ↔ ∃ x : B, isGeneratorSkewBrace x := Iff.rfl

/-- Inductive stages $B_n(x)$ building the subbrace $B(x)$ generated by $x \in B$ via repeated
multiplication and $\lambda$-action. -/
def iterBraceClosure {B : Type*} [SkewLeftBrace B] (x : B) : ℕ → Set B
  | 0 => {0, x}
  | n + 1 =>
    let C := iterBraceClosure x n
    {z | ∃ a ∈ C, ∃ b ∈ C, a * b = z} ∪ {z | ∃ a ∈ C, ∃ b ∈ C, lambdaFun a b = z}

private lemma zero_mem_iterBraceClosure {B : Type*} [SkewLeftBrace B] (x : B) (n : ℕ) :
    (0 : B) ∈ iterBraceClosure x n := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => exact Or.inl ⟨0, ih, 0, ih, mul_zero 0⟩

/-- Monotonicity of the inductive brace closure stages $B_m(x) \subseteq B_n(x)$ for $m \le n$. -/
theorem iterBraceClosure_mono {B : Type*} [SkewLeftBrace B] (x : B) {m n : ℕ} (h : m ≤ n) :
    iterBraceClosure x m ⊆ iterBraceClosure x n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro z hz
    exact Or.inl ⟨z, ih hz, 0, zero_mem_iterBraceClosure x _, mul_zero z⟩

private lemma iterBraceClosure_subset_closure {B : Type*} [SkewLeftBrace B] (x : B) (n : ℕ) :
    iterBraceClosure x n ⊆ (SkewLeftBrace.Subbrace.closure ({x} : Set B) : Set B) := by
  induction n with
  | zero =>
    rintro z (rfl | hz)
    · exact (SkewLeftBrace.Subbrace.closure {x}).zero_mem'
    · exact SkewLeftBrace.Subbrace.subset_closure hz
  | succ n ih =>
    rintro z (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact (SkewLeftBrace.Subbrace.closure {x}).mul_mem' (ih ha) (ih hb)
    · exact SkewLeftBrace.Subbrace.lambdaFun_mem (ih ha) (ih hb)

@[to_additive]
private lemma inv_mem_of_mul_closed {G : Type*} [Group G] [Finite G] {M : Set G}
    (hone : (1 : G) ∈ M) (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) {a : G} (ha : a ∈ M) :
    a⁻¹ ∈ M := by
  have hpow : ∀ k : ℕ, a ^ k ∈ M := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact hone
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ ha
  have hfin : IsOfFinOrder a := isOfFinOrder_of_finite a
  obtain ⟨m, hm_pos, hm⟩ := IsOfFinOrder.exists_pow_eq_one hfin
  have hinv : a⁻¹ = a ^ (m - 1) := by
    apply mul_left_cancel (a := a)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hm_pos, hm]
  rw [hinv]
  exact hpow (m - 1)

/-- In a finite skew left brace $B$, the subbrace $B(x)$ generated by $x \in B$ equals
$\bigcup_{n \in \mathbb{N}} B_n(x)$. -/
theorem subbrace_closure_singleton_eq_iUnion {B : Type*} [SkewLeftBrace B] [Finite B] (x : B) :
    (SkewLeftBrace.Subbrace.closure ({x} : Set B) : Set B) = ⋃ n : ℕ, iterBraceClosure x n := by
  apply Set.Subset.antisymm
  · let U : Set B := ⋃ n : ℕ, iterBraceClosure x n
    have hzero : (0 : B) ∈ U := Set.mem_iUnion.mpr ⟨0, zero_mem_iterBraceClosure x 0⟩
    have hone : (1 : B) ∈ U := by rwa [one_eq_zero]
    have hmul : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
      intro a ha b hb
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m k + 1, Or.inl ⟨a, ?_, b, ?_, rfl⟩⟩
      · exact iterBraceClosure_mono x (Nat.le_max_left m k) hm
      · exact iterBraceClosure_mono x (Nat.le_max_right m k) hk
    have hlam : ∀ a ∈ U, ∀ b ∈ U, lambdaFun a b ∈ U := by
      intro a ha b hb
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
      refine Set.mem_iUnion.mpr ⟨max m k + 1, Or.inr ⟨a, ?_, b, ?_, rfl⟩⟩
      · exact iterBraceClosure_mono x (Nat.le_max_left m k) hm
      · exact iterBraceClosure_mono x (Nat.le_max_right m k) hk
    have hinv : ∀ {a : B}, a ∈ U → a⁻¹ ∈ U := fun ha ↦ inv_mem_of_mul_closed hone hmul ha
    have hadd : ∀ {a b : B}, a ∈ U → b ∈ U → a + b ∈ U := by
      intro a b ha hb
      rw [add_eq_mul_lambdaFun_inv]
      exact hmul a ha (lambdaFun a⁻¹ b) (hlam a⁻¹ (hinv ha) b hb)
    have hneg : ∀ {a : B}, a ∈ U → -a ∈ U := fun ha ↦
      neg_mem_of_add_closed hzero (fun u hu v hv ↦ hadd hu hv) ha
    let S : SkewLeftBrace.Subbrace B :=
      { carrier := U
        zero_mem' := hzero
        add_mem' := hadd
        neg_mem' := hneg
        mul_mem' := fun ha hb ↦ hmul _ ha _ hb
        inv_mem' := hinv }
    have hxS : ({x} : Set B) ⊆ S :=
      Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩)
    exact (SkewLeftBrace.Subbrace.closure_le (S := S)).mpr hxS
  · exact Set.iUnion_subset fun n ↦ iterBraceClosure_subset_closure x n

/-! ### 3. Additive and Multiplicative Subgroup Closures of Sub-$q$-Cycle Sets -/

private lemma lambdaFun_mem_addSubgroup_closure {B : Type*} [SkewLeftBrace B]
    (X : SubQCycleSet B) {x : B} (hx : x ∈ X) {b : B}
    (hb : b ∈ AddSubgroup.closure (X : Set B)) :
    lambdaFun x b ∈ AddSubgroup.closure (X : Set B) := by
  have hmap : (AddSubgroup.closure (X : Set B)).map (lambdaAddAut x).toAddMonoidHom ≤
      AddSubgroup.closure (X : Set B) := by
    rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    exact AddSubgroup.subset_closure (X.sigma_symm_mem hx hy)
  exact hmap ⟨b, hb, rfl⟩

private lemma list_sum_mem_subgroup_closure {B : Type*} [SkewLeftBrace B]
    (X : SubQCycleSet B) :
    ∀ (l : List B), (∀ y ∈ l, y ∈ X) → l.sum ∈ Subgroup.closure (X : Set B)
  | [], _ => by
    rw [List.sum_nil, ← one_eq_zero]
    exact (Subgroup.closure (X : Set B)).one_mem
  | x :: xs, hl => by
    rw [List.sum_cons, add_eq_mul_lambdaFun_inv]
    have hx : x ∈ X := hl x List.mem_cons_self
    have hmap : lambdaFun x⁻¹ xs.sum = (xs.map (lambdaAddAut x⁻¹)).sum :=
      map_list_sum (lambdaAddAut x⁻¹) xs
    rw [hmap]
    refine (Subgroup.closure (X : Set B)).mul_mem (Subgroup.subset_closure hx)
      (list_sum_mem_subgroup_closure X (xs.map (lambdaAddAut x⁻¹)) fun z hz ↦ ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact X.sigma_mem hx (hl y (List.mem_cons_of_mem x hy))
termination_by l => l.length

private lemma list_prod_mem_addSubgroup_closure {B : Type*} [SkewLeftBrace B]
    (X : SubQCycleSet B) :
    ∀ (l : List B), (∀ y ∈ l, y ∈ X) → l.prod ∈ AddSubgroup.closure (X : Set B)
  | [], _ => by
    rw [List.prod_nil, one_eq_zero]
    exact (AddSubgroup.closure (X : Set B)).zero_mem
  | x :: xs, hl => by
    rw [List.prod_cons, mul_eq_add_lambdaFun]
    have hx : x ∈ X := hl x List.mem_cons_self
    have hxs : xs.prod ∈ AddSubgroup.closure (X : Set B) :=
      list_prod_mem_addSubgroup_closure X xs fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    exact (AddSubgroup.closure (X : Set B)).add_mem
      (AddSubgroup.subset_closure hx)
      (lambdaFun_mem_addSubgroup_closure X hx hxs)

/-- In a finite skew left brace $B$, the additive subgroup and multiplicative subgroup generated by
any sub-$q$-cycle set $X$ of $B$ have the same underlying set. -/
theorem addSubgroup_closure_eq_subgroup_closure {B : Type*} [SkewLeftBrace B] [Finite B]
    (X : SubQCycleSet B) :
    (AddSubgroup.closure (X : Set B) : Set B) = (Subgroup.closure (X : Set B) : Set B) := by
  apply Set.Subset.antisymm
  · let M : Set B := {a : B | ∃ l : List B, (∀ y ∈ l, y ∈ X) ∧ l.sum = a}
    have hzero : (0 : B) ∈ M := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), List.sum_nil⟩
    have hadd : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ M := by
      rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
      refine ⟨l₁ ++ l₂, fun y hy ↦ ?_, List.sum_append⟩
      rcases List.mem_append.mp hy with h1 | h2
      · exact hl₁ y h1
      · exact hl₂ y h2
    let H : AddSubgroup B :=
      { carrier := M
        zero_mem' := hzero
        add_mem' := fun ha hb ↦ hadd _ ha _ hb
        neg_mem' := fun ha ↦ neg_mem_of_add_closed hzero hadd ha }
    have hXH : (X : Set B) ⊆ H := fun x hx ↦
      ⟨[x], fun y hy ↦ (List.mem_singleton.mp hy).symm ▸ hx, List.sum_singleton⟩
    intro a ha
    obtain ⟨l, hl, rfl⟩ := (AddSubgroup.closure_le (K := H)).mpr hXH ha
    exact list_sum_mem_subgroup_closure X l hl
  · let M : Set B := {a : B | ∃ l : List B, (∀ y ∈ l, y ∈ X) ∧ l.prod = a}
    have hone : (1 : B) ∈ M := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), List.prod_nil⟩
    have hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
      rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
      refine ⟨l₁ ++ l₂, fun y hy ↦ ?_, List.prod_append⟩
      rcases List.mem_append.mp hy with h1 | h2
      · exact hl₁ y h1
      · exact hl₂ y h2
    let H : Subgroup B :=
      { carrier := M
        one_mem' := hone
        mul_mem' := fun ha hb ↦ hmul _ ha _ hb
        inv_mem' := fun ha ↦ inv_mem_of_mul_closed hone hmul ha }
    have hXH : (X : Set B) ⊆ H := fun x hx ↦
      ⟨[x], fun y hy ↦ (List.mem_singleton.mp hy).symm ▸ hx, List.prod_singleton⟩
    intro a ha
    obtain ⟨l, hl, rfl⟩ := (Subgroup.closure_le (K := H)).mpr hXH ha
    exact list_prod_mem_addSubgroup_closure X l hl

/-- On a finite skew left brace $B$, a $\mathcal{G}(B)$-invariant subset $X \subseteq B$ is a
cycle base if and only if $X$ multiplicatively generates $B$. -/
theorem isCycleBase_iff_subgroup_closure {B : Type*} [SkewLeftBrace B] [Finite B] {X : Set B}
    (hinv : ∀ g ∈ permGroup B, ∀ x ∈ X, g x ∈ X) :
    IsCycleBase X ↔ Subgroup.closure X = ⊤ := by
  let S : SubQCycleSet B :=
    { carrier := X
      sigma_mem' := fun _ hb ↦ hinv (sigma _) (sigma_mem_permGroup B _) _ hb
      colon_mem' := fun _ hb ↦ hinv (delta _) (delta_mem_permGroup B _) _ hb
      sigma_symm_mem' := fun _ hb ↦ hinv (sigma _)⁻¹ (inv_mem (sigma_mem_permGroup B _)) _ hb
      delta_symm_mem' := fun _ hb ↦ hinv (delta _)⁻¹ (inv_mem (delta_mem_permGroup B _)) _ hb }
  have heq := addSubgroup_closure_eq_subgroup_closure S
  rw [isCycleBase_iff]
  refine ⟨fun ⟨_, hadd⟩ ↦ ?_, fun hmul ↦ ⟨hinv, ?_⟩⟩
  · ext a
    simp only [Subgroup.mem_top, iff_true]
    change a ∈ (Subgroup.closure (S : Set B) : Set B)
    rw [← heq]
    change a ∈ AddSubgroup.closure X
    rw [hadd]
    exact AddSubgroup.mem_top a
  · ext a
    simp only [AddSubgroup.mem_top, iff_true]
    change a ∈ (AddSubgroup.closure (S : Set B) : Set B)
    rw [heq]
    change a ∈ Subgroup.closure X
    rw [hmul]
    exact Subgroup.mem_top a

private lemma subQCycleSet_permGroup_invariance {B : Type*} [SkewLeftBrace B]
    (X : SubQCycleSet B) (hmul : Subgroup.closure (X : Set B) = ⊤) :
    ∀ g ∈ permGroup B, ∀ y ∈ X, g y ∈ X := by
  have ha_closed : ∀ a : B,
      (∀ y ∈ X, sigma a y ∈ X) ∧ (∀ y ∈ X, (sigma a).symm y ∈ X) ∧
      (∀ y ∈ X, delta a y ∈ X) ∧ (∀ y ∈ X, (delta a).symm y ∈ X) := by
    intro a
    have ha : a ∈ Subgroup.closure (X : Set B) := hmul ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact ⟨fun y hy ↦ X.sigma_mem hx hy, fun y hy ↦ X.sigma_symm_mem hx hy,
        fun y hy ↦ X.colon_mem hx hy, fun y hy ↦ X.delta_symm_mem hx hy⟩
    · have hs1 : ∀ y : B, sigma (1 : B) y = y := fun y ↦ by
        change lambdaFun (1 : B)⁻¹ y = y
        rw [inv_one, lambdaFun_one]
      have hd1 : ∀ y : B, delta (1 : B) y = y := fun y ↦ by
        change (1 : B)⁻¹ * y - (1 : B)⁻¹ = y
        rw [inv_one, one_mul, one_eq_zero, sub_zero]
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rwa [hs1]
      · rwa [(sigma (1 : B)).symm_apply_eq.mpr (hs1 y).symm]
      · rwa [hd1]
      · rwa [(delta (1 : B)).symm_apply_eq.mpr (hd1 y).symm]
    · intro u v _ _ ihu ihv
      have hsmul : ∀ z : B, sigma (u * v) z = sigma v (sigma u z) := fun z ↦ by
        change lambdaFun (u * v)⁻¹ z = lambdaFun v⁻¹ (lambdaFun u⁻¹ z)
        rw [mul_inv_rev, lambdaFun_mul]
      have hdmul : ∀ z : B, delta (u * v) z = delta v (delta u z) := fun z ↦ by
        change (u * v)⁻¹ * z - (u * v)⁻¹ = v⁻¹ * (u⁻¹ * z - u⁻¹) - v⁻¹
        rw [mul_inv_rev, SkewLeftBrace.mul_sub, mul_assoc, add_sub_cancel_right]
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hsmul]; exact ihv.1 _ (ihu.1 y hy)
      · have hsym : (sigma (u * v)).symm y = (sigma u).symm ((sigma v).symm y) := by
          apply (sigma (u * v)).injective
          rw [Equiv.apply_symm_apply, hsmul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsym]; exact ihu.2.1 _ (ihv.2.1 y hy)
      · rw [hdmul]; exact ihv.2.2.1 _ (ihu.2.2.1 y hy)
      · have hsym : (delta (u * v)).symm y = (delta u).symm ((delta v).symm y) := by
          apply (delta (u * v)).injective
          rw [Equiv.apply_symm_apply, hdmul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsym]; exact ihu.2.2.2 _ (ihv.2.2.2 y hy)
    · intro u _ ihu
      have hsinv : ∀ y : B, sigma u⁻¹ y = (sigma u).symm y := fun y ↦ by
        change lambdaFun u⁻¹⁻¹ y = lambdaFun u y
        rw [inv_inv]
      have hdinv : ∀ y : B, delta u⁻¹ y = (delta u).symm y := fun y ↦ by
        apply (delta u).injective
        rw [Equiv.apply_symm_apply]
        change u⁻¹ * (u⁻¹⁻¹ * y - u⁻¹⁻¹) - u⁻¹ = y
        rw [inv_inv, SkewLeftBrace.mul_sub, inv_mul_cancel_left, inv_mul_cancel, one_eq_zero,
          sub_zero, add_sub_cancel_right]
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hsinv]; exact ihu.2.1 y hy
      · have h1 : (sigma u⁻¹) ((sigma u) y) = y := by
          rw [hsinv, Equiv.symm_apply_apply]
        rw [(sigma u⁻¹).symm_apply_eq.mpr h1.symm]
        exact ihu.1 y hy
      · rw [hdinv]; exact ihu.2.2.2 y hy
      · have h1 : (delta u⁻¹) ((delta u) y) = y := by
          rw [hdinv, Equiv.symm_apply_apply]
        rw [(delta u⁻¹).symm_apply_eq.mpr h1.symm]
        exact ihu.2.2.1 y hy
  have hinv_all : ∀ k ∈ permGroup B, (∀ z ∈ X, k z ∈ X) ∧ (∀ z ∈ X, k.symm z ∈ X) := by
    intro k hk
    refine Subgroup.closure_induction
      (p := fun k _ ↦ (∀ z ∈ X, k z ∈ X) ∧ (∀ z ∈ X, k.symm z ∈ X))
      ?_ ⟨fun _ hz ↦ hz, fun _ hz ↦ hz⟩
      (fun k₁ k₂ _ _ ihk1 ihk2 ↦
        ⟨fun z hz ↦ ihk1.1 _ (ihk2.1 z hz), fun z hz ↦ ihk2.2 _ (ihk1.2 z hz)⟩)
      (fun k₁ _ ihk ↦ ⟨fun z hz ↦ ihk.2 z hz, fun z hz ↦ ihk.1 z hz⟩) hk
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(ha_closed a).1, (ha_closed a).2.1⟩
    · exact ⟨(ha_closed a).2.2.1, (ha_closed a).2.2.2⟩
  exact fun g hg y hy ↦ (hinv_all g hg).1 y hy

/-- Every transitive cycle base of a finite skew left brace $B$ is an indecomposable sub-$q$-cycle
set of $B$. -/
theorem IsTransitiveCycleBase.isIndecomposable {B : Type*} [SkewLeftBrace B] [Finite B]
    {X : Set B} (hX : IsTransitiveCycleBase X) :
    @IsIndecomposable (hX.toSubQCycleSet) (subQCycleSetInst _) (subQCycleSetRegular _) := by
  let S := hX.toSubQCycleSet
  let instQ : QCycleSet S := subQCycleSetInst S
  let instR : IsRegular S := subQCycleSetRegular S
  have hne : Nonempty S := hX.1.to_subtype
  rw [@isIndecomposable_iff_pretransitive S instQ instR hne, MulAction.isPretransitive_iff]
  have hmul : Subgroup.closure (S : Set B) = ⊤ :=
    (isCycleBase_iff_subgroup_closure hX.isCycleBase.1).mp hX.isCycleBase
  have ha_lift : ∀ a : B, ∃ g : @permGroup S instQ instR, ∀ z : S, (g.1 z).1 = sigma a z.1 := by
    intro a
    have ha : a ∈ Subgroup.closure (S : Set B) := hmul ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      refine ⟨⟨@sigma S instQ ⟨x, hx⟩, @sigma_mem_permGroup S instQ instR ⟨x, hx⟩⟩,
        fun _ ↦ rfl⟩
    · refine ⟨1, fun z ↦ ?_⟩
      change z.1 = lambdaFun (1 : B)⁻¹ z.1
      rw [inv_one, lambdaFun_one]
    · rintro u v _ _ ⟨gu, hgu⟩ ⟨gv, hgv⟩
      refine ⟨gv * gu, fun z ↦ ?_⟩
      change (gv.1 (gu.1 z)).1 = lambdaFun (u * v)⁻¹ z.1
      rw [hgv, hgu]
      change lambdaFun v⁻¹ (lambdaFun u⁻¹ z.1) = lambdaFun (u * v)⁻¹ z.1
      rw [mul_inv_rev, lambdaFun_mul]
    · rintro u _ ⟨gu, hgu⟩
      refine ⟨gu⁻¹, fun z ↦ ?_⟩
      apply (sigma u).injective
      have h1 := hgu ((gu⁻¹).1 z)
      have h2 : gu.1 ((gu⁻¹).1 z) = z := gu.1.apply_symm_apply z
      rw [← h1, congr_arg Subtype.val h2]
      change z.1 = lambdaFun u⁻¹ (lambdaFun u⁻¹⁻¹ z.1)
      rw [inv_inv, ← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
  have hd_lift : ∀ a : B, ∃ g : @permGroup S instQ instR, ∀ z : S, (g.1 z).1 = delta a z.1 := by
    intro a
    have ha : a ∈ Subgroup.closure (S : Set B) := hmul ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      refine ⟨⟨@delta S instQ instR ⟨x, hx⟩, @delta_mem_permGroup S instQ instR ⟨x, hx⟩⟩,
        fun _ ↦ rfl⟩
    · refine ⟨1, fun z ↦ ?_⟩
      change z.1 = (1 : B)⁻¹ * z.1 - (1 : B)⁻¹
      rw [inv_one, one_mul, one_eq_zero, sub_zero]
    · rintro u v _ _ ⟨gu, hgu⟩ ⟨gv, hgv⟩
      refine ⟨gv * gu, fun z ↦ ?_⟩
      change (gv.1 (gu.1 z)).1 = (u * v)⁻¹ * z.1 - (u * v)⁻¹
      rw [hgv, hgu]
      change v⁻¹ * (u⁻¹ * z.1 - u⁻¹) - v⁻¹ = (u * v)⁻¹ * z.1 - (u * v)⁻¹
      rw [mul_inv_rev, SkewLeftBrace.mul_sub, mul_assoc, add_sub_cancel_right]
    · rintro u _ ⟨gu, hgu⟩
      refine ⟨gu⁻¹, fun z ↦ ?_⟩
      apply (delta u).injective
      have h1 := hgu ((gu⁻¹).1 z)
      have h2 : gu.1 ((gu⁻¹).1 z) = z := gu.1.apply_symm_apply z
      rw [← h1, congr_arg Subtype.val h2]
      change z.1 = u⁻¹ * (u⁻¹⁻¹ * z.1 - u⁻¹⁻¹) - u⁻¹
      rw [inv_inv, SkewLeftBrace.mul_sub, inv_mul_cancel_left, inv_mul_cancel, one_eq_zero,
        sub_zero, add_sub_cancel_right]
  have hg_lift : ∀ g ∈ permGroup B, ∃ g' : @permGroup S instQ instR,
      ∀ z : S, (g'.1 z).1 = g z.1 := by
    intro g hg
    refine Subgroup.closure_induction ?_ ⟨1, fun _ ↦ rfl⟩ ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ha_lift a
      · exact hd_lift a
    · rintro g₁ g₂ _ _ ⟨g₁', hg₁'⟩ ⟨g₂', hg₂'⟩
      exact ⟨g₁' * g₂', fun z ↦ by
        simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg₂', hg₁']⟩
    · rintro g₁ _ ⟨g₁', hg₁'⟩
      refine ⟨g₁'⁻¹, fun z ↦ ?_⟩
      apply g₁.injective
      have h1 := hg₁' ((g₁'⁻¹).1 z)
      have h2 : g₁'.1 ((g₁'⁻¹).1 z) = z := g₁'.1.apply_symm_apply z
      rw [← h1, congr_arg Subtype.val h2]
      exact (g₁.apply_symm_apply z.1).symm
  obtain ⟨x₀, hx₀, horb⟩ := hX.2.1
  let x₀' : S := ⟨x₀, hx₀⟩
  have hfrom : ∀ y : S, ∃ g : @permGroup S instQ instR, g • x₀' = y := by
    intro y
    have hy : y.1 ∈ MulAction.orbit (permGroup B) x₀ := horb ▸ y.2
    obtain ⟨g, hg⟩ := hy
    obtain ⟨g', hg'⟩ := hg_lift g.1 g.2
    exact ⟨g', Subtype.ext ((hg' x₀').trans hg)⟩
  intro a b
  obtain ⟨ga, hga⟩ := hfrom a
  obtain ⟨gb, hgb⟩ := hfrom b
  refine ⟨gb * ga⁻¹, ?_⟩
  rw [mul_smul, inv_smul_eq_iff.mpr hga.symm, hgb]

/-! ### 4. Orbit and Generated Sub-$q$-Cycle Set of a Generator -/

/-- If $x$ generates a finite skew left brace $B$, then the $\mathcal{G}(B)$-orbit of $x$ is a
transitive cycle base of $B$. -/
theorem isTransitiveCycleBase_orbit_of_generator {B : Type*} [SkewLeftBrace B] [Finite B] {x : B}
    (hx : isGeneratorSkewBrace x) :
    IsTransitiveCycleBase (MulAction.orbit (permGroup B) x) := by
  let O : Set B := MulAction.orbit (permGroup B) x
  have hinv : ∀ g ∈ permGroup B, ∀ y ∈ O, g y ∈ O := by
    rintro g hg _ ⟨h, rfl⟩
    exact ⟨⟨g, hg⟩ * h, mul_smul ⟨g, hg⟩ h x⟩
  have hiter : ∀ n : ℕ, iterBraceClosure x n ⊆ (Subgroup.closure O : Set B) := by
    intro n
    induction n with
    | zero =>
      rintro z (rfl | hz)
      · rw [← one_eq_zero]
        exact (Subgroup.closure O).one_mem
      · exact Subgroup.subset_closure (hz ▸ MulAction.mem_orbit_self x)
    | succ n ih =>
      rintro z (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact (Subgroup.closure O).mul_mem (ih ha) (ih hb)
      · let S_O : SubQCycleSet B :=
          { carrier := O
            sigma_mem' := fun _ hy ↦ hinv (sigma _) (sigma_mem_permGroup B _) _ hy
            colon_mem' := fun _ hy ↦ hinv (delta _) (delta_mem_permGroup B _) _ hy
            sigma_symm_mem' := fun _ hy ↦
              hinv (sigma _)⁻¹ (inv_mem (sigma_mem_permGroup B _)) _ hy
            delta_symm_mem' := fun _ hy ↦
              hinv (delta _)⁻¹ (inv_mem (delta_mem_permGroup B _)) _ hy }
        have heq := addSubgroup_closure_eq_subgroup_closure S_O
        have hb_add : b ∈ AddSubgroup.closure O := by
          change b ∈ (AddSubgroup.closure (S_O : Set B) : Set B)
          rw [heq]
          exact ih hb
        have hmap : (AddSubgroup.closure O).map (lambdaAddAut a).toAddMonoidHom ≤
            AddSubgroup.closure O := by
          rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
          rintro _ ⟨y, hy, rfl⟩
          exact AddSubgroup.subset_closure
            (hinv (sigma a)⁻¹ (inv_mem (sigma_mem_permGroup B a)) y hy)
        have hlam_add : lambdaFun a b ∈ AddSubgroup.closure O := hmap ⟨b, hb_add, rfl⟩
        change lambdaFun a b ∈ (Subgroup.closure (S_O : Set B) : Set B)
        rw [← heq]
        exact hlam_add
  have hmul_top : Subgroup.closure O = ⊤ := by
    ext z
    simp only [Subgroup.mem_top, iff_true]
    have hz : z ∈ (SkewLeftBrace.Subbrace.closure ({x} : Set B) : Set B) := by
      rw [hx]
      exact SkewLeftBrace.Subbrace.mem_top z
    rw [subbrace_closure_singleton_eq_iUnion] at hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    exact hiter n hn
  have hcb : IsCycleBase O := (isCycleBase_iff_subgroup_closure hinv).mpr hmul_top
  exact ⟨⟨x, MulAction.mem_orbit_self x⟩, ⟨x, MulAction.mem_orbit_self x, rfl⟩, hcb.2⟩

/-- If $x$ generates a finite skew left brace $B$, then the sub-$q$-cycle set $\langle x \rangle$
generated by $x$ multiplicatively generates $B$. -/
theorem subgroup_closure_qCycleClosure_eq_top {B : Type*} [SkewLeftBrace B] [Finite B] {x : B}
    (hx : isGeneratorSkewBrace x) :
    Subgroup.closure (SubQCycleSet.closure ({x} : Set B) : Set B) = ⊤ := by
  let C := SubQCycleSet.closure ({x} : Set B)
  have heq := addSubgroup_closure_eq_subgroup_closure C
  have hlam_closed : ∀ a ∈ Subgroup.closure (C : Set B), ∀ b ∈ AddSubgroup.closure (C : Set B),
      lambdaFun a b ∈ AddSubgroup.closure (C : Set B) := by
    intro a ha
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · intro y hy b hb
      exact lambdaFun_mem_addSubgroup_closure C hy hb
    · intro b hb
      rwa [lambdaFun_one]
    · intro u v _ _ ihu ihv b hb
      rw [lambdaFun_mul]
      exact ihu _ (ihv b hb)
    · intro u _ ihu b hb
      let H := AddSubgroup.closure (C : Set B)
      let f : H → H := fun z ↦ ⟨lambdaFun u z.1, ihu z.1 z.2⟩
      have hinj : Function.Injective f := fun z₁ z₂ h ↦
        Subtype.ext ((lambdaAddAut u).injective (congr_arg Subtype.val h))
      obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨b, hb⟩
      have hval : lambdaFun u z.1 = b := congr_arg Subtype.val hz
      rw [← hval, ← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
      exact z.2
  have hiter : ∀ n : ℕ, iterBraceClosure x n ⊆ (Subgroup.closure (C : Set B) : Set B) := by
    intro n
    induction n with
    | zero =>
      rintro z (rfl | hz)
      · rw [← one_eq_zero]
        exact (Subgroup.closure (C : Set B)).one_mem
      · exact Subgroup.subset_closure (SubQCycleSet.subset_closure hz)
    | succ n ih =>
      rintro z (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact (Subgroup.closure (C : Set B)).mul_mem (ih ha) (ih hb)
      · have hb_add : b ∈ AddSubgroup.closure (C : Set B) := by
          change b ∈ (AddSubgroup.closure (C : Set B) : Set B)
          rw [heq]
          exact ih hb
        have hlam_add : lambdaFun a b ∈ AddSubgroup.closure (C : Set B) :=
          hlam_closed a (ih ha) b hb_add
        change lambdaFun a b ∈ (Subgroup.closure (C : Set B) : Set B)
        rw [← heq]
        exact hlam_add
  ext z
  simp only [Subgroup.mem_top, iff_true]
  have hz : z ∈ (SkewLeftBrace.Subbrace.closure ({x} : Set B) : Set B) := by
    rw [hx]
    exact SkewLeftBrace.Subbrace.mem_top z
  rw [subbrace_closure_singleton_eq_iUnion] at hz
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  exact hiter n hn

/-! ### 5. Main Characterizations of One-Generator Finite Skew Left Braces -/

private def subbraceToSubQCycleSet {B : Type*} [SkewLeftBrace B]
    (S : SkewLeftBrace.Subbrace B) : SubQCycleSet B where
  carrier := S
  sigma_mem' {a b} ha hb := S.lambdaFun_mem (S.inv_mem' ha) hb
  colon_mem' {a b} ha hb := sub_mem (S.mul_mem' (S.inv_mem' ha) hb) (S.inv_mem' ha)
  sigma_symm_mem' {a b} ha hb := S.lambdaFun_mem ha hb
  delta_symm_mem' {a b} ha hb := by
    have heq : (delta a).symm b = a * (b + a⁻¹) := by
      apply (delta a).injective
      rw [Equiv.apply_symm_apply]
      change b = a⁻¹ * (a * (b + a⁻¹)) - a⁻¹
      rw [inv_mul_cancel_left, add_sub_cancel_right]
    rw [heq]
    exact S.mul_mem' ha (S.add_mem' hb (S.inv_mem' ha))

private lemma subQCycleSet_closure_singleton_eq_iff {Y : Type*} [QCycleSet Y] [IsRegular Y]
    (X : SubQCycleSet Y) {x : Y} (hx : x ∈ X) :
    SubQCycleSet.closure ({x} : Set Y) = X ↔
      @isGeneratorQCycleSet X (subQCycleSetInst X) (subQCycleSetRegular X) ⟨x, hx⟩ := by
  let instQ := subQCycleSetInst X
  let instR := subQCycleSetRegular X
  constructor
  · intro hcl
    let T : @SubQCycleSet X instQ instR := @SubQCycleSet.closure X instQ instR {⟨x, hx⟩}
    let T' : SubQCycleSet Y :=
      { carrier := Subtype.val '' (T : Set X)
        sigma_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨@sigma X instQ a b, @SubQCycleSet.sigma_mem X instQ instR T _ _ ha hb, rfl⟩
        colon_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨@colon X instQ a b, @SubQCycleSet.colon_mem X instQ instR T _ _ ha hb, rfl⟩
        sigma_symm_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨(@sigma X instQ a).symm b,
            @SubQCycleSet.sigma_symm_mem X instQ instR T _ _ ha hb, rfl⟩
        delta_symm_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          refine ⟨(@delta X instQ instR a).symm b,
            @SubQCycleSet.delta_symm_mem X instQ instR T _ _ ha hb, ?_⟩
          apply (delta a.1).injective
          rw [Equiv.apply_symm_apply]
          exact congr_arg Subtype.val ((@delta X instQ instR a).apply_symm_apply b) }
    have hxT' : x ∈ T' :=
      ⟨⟨x, hx⟩, @SubQCycleSet.subset_closure X instQ instR {⟨x, hx⟩} _ (Set.mem_singleton _), rfl⟩
    have hXT' : X ≤ T' := hcl ▸ SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr hxT')
    exact @SubQCycleSet.ext X instQ instR T ⊤ fun z ↦
      ⟨fun _ ↦ @SubQCycleSet.mem_top X instQ instR z, fun _ ↦ by
        obtain ⟨w, hw, hval⟩ := hXT' z.2
        exact Subtype.ext hval ▸ hw⟩
  · intro hg
    let C := SubQCycleSet.closure ({x} : Set Y)
    let CX : @SubQCycleSet X instQ instR :=
      { carrier := {z : X | z.1 ∈ C}
        sigma_mem' := fun ha hb ↦ C.sigma_mem ha hb
        colon_mem' := fun ha hb ↦ C.colon_mem ha hb
        sigma_symm_mem' := fun ha hb ↦ C.sigma_symm_mem ha hb
        delta_symm_mem' := fun {a b} ha hb ↦ by
          have hval : ((@delta X instQ instR a).symm b).1 = (delta a.1).symm b.1 := by
            apply (delta a.1).injective
            rw [Equiv.apply_symm_apply]
            exact congr_arg Subtype.val ((@delta X instQ instR a).apply_symm_apply b)
          change ((@delta X instQ instR a).symm b).1 ∈ C
          rw [hval]
          exact C.delta_symm_mem ha hb }
    have hxCX : (⟨x, hx⟩ : X) ∈ CX := SubQCycleSet.subset_closure (Set.mem_singleton x)
    have htopCX : (⊤ : @SubQCycleSet X instQ instR) ≤ CX :=
      hg ▸ (@SubQCycleSet.closure_le X instQ instR {⟨x, hx⟩} CX).mpr
        (Set.singleton_subset_iff.mpr hxCX)
    exact le_antisymm (SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr hx))
      fun z hz ↦ htopCX (@SubQCycleSet.mem_top X instQ instR ⟨z, hz⟩)

/-- For an indecomposable sub-$q$-cycle set $X$ of a finite skew left brace $B$ and $x \in X$,
$x$ generates $B$ as a skew left brace if and only if $X$ is a transitive cycle base of $B$ and
$x$ generates $X$ as a $q$-cycle set. -/
theorem oneGenSkewBrace_element_iff {B : Type*} [SkewLeftBrace B] [Finite B]
    (X : SubQCycleSet B) (hX : @IsIndecomposable X (subQCycleSetInst X) (subQCycleSetRegular X))
    {x : B} (hx : x ∈ X) :
    isGeneratorSkewBrace x ↔
      IsTransitiveCycleBase (X : Set B) ∧ SubQCycleSet.closure ({x} : Set B) = X := by
  constructor
  · intro hg
    have hTCB_orb : IsTransitiveCycleBase (MulAction.orbit (permGroup B) x) :=
      isTransitiveCycleBase_orbit_of_generator hg
    let O := MulAction.orbit (permGroup B) x
    let C := SubQCycleSet.closure ({x} : Set B)
    have hmulC : Subgroup.closure (C : Set B) = ⊤ :=
      subgroup_closure_qCycleClosure_eq_top hg
    have hC_inv : ∀ g ∈ permGroup B, ∀ y ∈ C, g y ∈ C :=
      subQCycleSet_permGroup_invariance C hmulC
    have hOC : O ⊆ (C : Set B) := by
      rintro _ ⟨g, rfl⟩
      exact hC_inv g.1 g.2 x (SubQCycleSet.subset_closure (Set.mem_singleton x))
    have hCX_le : C ≤ X :=
      SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr hx)
    let instQ := subQCycleSetInst X
    let instR := subQCycleSetRegular X
    have hO_inv : ∀ g ∈ permGroup B, ∀ y ∈ O, g y ∈ O := hTCB_orb.isCycleBase.1
    let OX : @SubQCycleSet X instQ instR :=
      { carrier := {z : X | z.1 ∈ O}
        sigma_mem' := fun {a b} _ hb ↦ hO_inv (sigma a.1) (sigma_mem_permGroup B a.1) b.1 hb
        colon_mem' := fun {a b} _ hb ↦ hO_inv (delta a.1) (delta_mem_permGroup B a.1) b.1 hb
        sigma_symm_mem' := fun {a b} _ hb ↦
          hO_inv (sigma a.1)⁻¹ (inv_mem (sigma_mem_permGroup B a.1)) b.1 hb
        delta_symm_mem' := fun {a b} _ hb ↦ by
          have hval : ((@delta X instQ instR a).symm b).1 = (delta a.1).symm b.1 := by
            apply (delta a.1).injective
            rw [Equiv.apply_symm_apply]
            exact congr_arg Subtype.val ((@delta X instQ instR a).apply_symm_apply b)
          change ((@delta X instQ instR a).symm b).1 ∈ O
          rw [hval]
          exact hO_inv (delta a.1)⁻¹ (inv_mem (delta_mem_permGroup B a.1)) b.1 hb }
    let OXc : @SubQCycleSet X instQ instR :=
      { carrier := {z : X | z.1 ∉ O}
        sigma_mem' := fun {a b} _ hb hmem ↦ hb (by
          have h := hO_inv (sigma a.1)⁻¹ (inv_mem (sigma_mem_permGroup B a.1)) _ hmem
          change (sigma a.1).symm (sigma a.1 b.1) ∈ O at h
          rwa [Equiv.symm_apply_apply] at h)
        colon_mem' := fun {a b} _ hb hmem ↦ hb (by
          have h := hO_inv (delta a.1)⁻¹ (inv_mem (delta_mem_permGroup B a.1)) _ hmem
          change (delta a.1).symm (delta a.1 b.1) ∈ O at h
          rwa [Equiv.symm_apply_apply] at h)
        sigma_symm_mem' := fun {a b} _ hb hmem ↦ hb (by
          have h := hO_inv (sigma a.1) (sigma_mem_permGroup B a.1) _ hmem
          change sigma a.1 ((sigma a.1).symm b.1) ∈ O at h
          rwa [Equiv.apply_symm_apply] at h)
        delta_symm_mem' := fun {a b} _ hb hmem ↦ hb (by
          have hval : ((@delta X instQ instR a).symm b).1 = (delta a.1).symm b.1 := by
            apply (delta a.1).injective
            rw [Equiv.apply_symm_apply]
            exact congr_arg Subtype.val ((@delta X instQ instR a).apply_symm_apply b)
          change ((@delta X instQ instR a).symm b).1 ∈ O at hmem
          rw [hval] at hmem
          have h := hO_inv (delta a.1) (delta_mem_permGroup B a.1) _ hmem
          rwa [Equiv.apply_symm_apply] at h) }
    have hunion : (OX : Set X) ∪ (OXc : Set X) = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      exact em (z.1 ∈ O)
    have hdisj : Disjoint (OX : Set X) (OXc : Set X) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz2 hz1
    have hOXc_empty : (OXc : Set X) = ∅ := by
      rcases hX.2 OX OXc hunion hdisj with h1 | h2
      · have hxOX : (⟨x, hx⟩ : X) ∈ (OX : Set X) := MulAction.mem_orbit_self x
        rw [h1] at hxOX
        exact False.elim hxOX
      · exact h2
    have hXO : (X : Set B) ⊆ O := by
      intro z hz
      by_contra hzO
      have hzOXc : (⟨z, hz⟩ : X) ∈ (OXc : Set X) := hzO
      rw [hOXc_empty] at hzOXc
      exact hzOXc
    have horb_eq : (X : Set B) = O := Set.Subset.antisymm hXO (hOC.trans hCX_le)
    have hCX : C = X :=
      SubQCycleSet.ext fun z ↦ ⟨fun hz ↦ hCX_le hz, fun hz ↦ hOC (horb_eq ▸ hz)⟩
    exact ⟨horb_eq.symm ▸ hTCB_orb, hCX⟩
  · rintro ⟨hTCB, hcl⟩
    let S := SkewLeftBrace.Subbrace.closure ({x} : Set B)
    have hxS : x ∈ subbraceToSubQCycleSet S :=
      SkewLeftBrace.Subbrace.subset_closure (Set.mem_singleton x)
    have hXS : (X : Set B) ⊆ (S : Set B) := by
      have hle : SubQCycleSet.closure ({x} : Set B) ≤ subbraceToSubQCycleSet S :=
        SubQCycleSet.closure_le.mpr (Set.singleton_subset_iff.mpr hxS)
      rwa [hcl] at hle
    have hadd_le : AddSubgroup.closure (X : Set B) ≤ S.toAddSubgroup :=
      (AddSubgroup.closure_le S.toAddSubgroup).mpr hXS
    rw [hTCB.2.2] at hadd_le
    exact SkewLeftBrace.Subbrace.ext fun z ↦
      ⟨fun _ ↦ SkewLeftBrace.Subbrace.mem_top z, fun _ ↦ hadd_le (AddSubgroup.mem_top z)⟩

/-- An indecomposable sub-$q$-cycle set $X$ of a finite skew left brace $B$ contains a skew brace
generator of $B$ if and only if $X$ is a transitive cycle base and a one-generator $q$-cycle set.
-/
theorem oneGenSkewBrace_iff_transitiveCycleBase_oneGen {B : Type*} [SkewLeftBrace B] [Finite B]
    (X : SubQCycleSet B) (hX : @IsIndecomposable X (subQCycleSetInst X) (subQCycleSetRegular X)) :
    (∃ x ∈ X, isGeneratorSkewBrace x) ↔
      IsTransitiveCycleBase (X : Set B) ∧
        @isOneGeneratorQCycleSet X (subQCycleSetInst X) (subQCycleSetRegular X) := by
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨hTCB, hcl⟩ := (oneGenSkewBrace_element_iff X hX hx).mp hg
    refine ⟨hTCB, ⟨x, hx⟩, ?_⟩
    exact (subQCycleSet_closure_singleton_eq_iff X hx).mp hcl
  · rintro ⟨hTCB, ⟨x, hx⟩, hg⟩
    have hcl := (subQCycleSet_closure_singleton_eq_iff X hx).mpr hg
    exact ⟨x, hx, (oneGenSkewBrace_element_iff X hX hx).mpr ⟨hTCB, hcl⟩⟩

/-- Every element of an indecomposable sub-$q$-cycle set $X$ of a finite skew left brace $B$ is a
skew brace generator of $B$ if and only if $X$ is a transitive cycle base and an irreducible
$q$-cycle set. -/
theorem forall_oneGenSkewBrace_iff_transitiveCycleBase_irreducible {B : Type*} [SkewLeftBrace B]
    [Finite B] (X : SubQCycleSet B)
    (hX : @IsIndecomposable X (subQCycleSetInst X) (subQCycleSetRegular X)) :
    (∀ x ∈ X, isGeneratorSkewBrace x) ↔
      IsTransitiveCycleBase (X : Set B) ∧
        @IsIrreducibleQCycleSet X (subQCycleSetInst X) (subQCycleSetRegular X) := by
  let instQ := subQCycleSetInst X
  let instR := subQCycleSetRegular X
  have hne : Nonempty X := hX.1
  obtain ⟨⟨x₀, hx₀⟩⟩ := hne
  constructor
  · intro hall
    obtain ⟨hTCB, _⟩ := (oneGenSkewBrace_element_iff X hX hx₀).mp (hall x₀ hx₀)
    refine ⟨hTCB, (@isIrreducible_iff_forall_closure_singleton X instQ instR).mpr fun z ↦ ?_⟩
    obtain ⟨_, hcl⟩ := (oneGenSkewBrace_element_iff X hX z.2).mp (hall z.1 z.2)
    exact (subQCycleSet_closure_singleton_eq_iff X z.2).mp hcl
  · rintro ⟨hTCB, hirr⟩ x hx
    have hgen := (@isIrreducible_iff_forall_closure_singleton X instQ instR).mp hirr ⟨x, hx⟩
    have hcl := (subQCycleSet_closure_singleton_eq_iff X hx).mpr hgen
    exact (oneGenSkewBrace_element_iff X hX hx).mpr ⟨hTCB, hcl⟩

/-- A finite skew left brace $B$ is one-generator if and only if there exists $x \in B$ whose
$\mathcal{G}(B)$-orbit is a transitive cycle base generated as a $q$-cycle set by $x$. -/
theorem isOneGeneratorSkewBrace_iff_exists_orbit_oneGen (B : Type*) [SkewLeftBrace B] [Finite B] :
    isOneGeneratorSkewBrace B ↔
      ∃ x : B, IsTransitiveCycleBase (MulAction.orbit (permGroup B) x) ∧
        (SubQCycleSet.closure ({x} : Set B) : Set B) = MulAction.orbit (permGroup B) x := by
  constructor
  · rintro ⟨x, hx⟩
    have hTCB := isTransitiveCycleBase_orbit_of_generator hx
    let X := hTCB.toSubQCycleSet
    have hxX : x ∈ X := MulAction.mem_orbit_self x
    obtain ⟨_, hcl⟩ := (oneGenSkewBrace_element_iff X hTCB.isIndecomposable hxX).mp hx
    exact ⟨x, hTCB, congr_arg (SetLike.coe : SubQCycleSet B → Set B) hcl⟩
  · rintro ⟨x, hTCB, hcl⟩
    let X := hTCB.toSubQCycleSet
    have hxX : x ∈ X := MulAction.mem_orbit_self x
    have hcl' : SubQCycleSet.closure ({x} : Set B) = X :=
      SubQCycleSet.ext fun z ↦ Set.ext_iff.mp hcl z
    exact ⟨x, (oneGenSkewBrace_element_iff X hTCB.isIndecomposable hxX).mpr ⟨hTCB, hcl'⟩⟩

/-! ### 6. Non-Degenerate Joint-Hypothesis Witnesses -/

/-- The left brace $(\mathbb{Z}/4\mathbb{Z}, +, \circ)$ with $a \circ b = a + b + 2ab$ is not
trivial, since $1 \circ 1 = 0 \ne 2 = 1 + 1$. -/
theorem not_isTrivial_zmodSqLeftBrace_two :
    ¬ @LeftBrace.IsTrivial (ZMod (2 ^ 2)) (zmodSqLeftBrace 2) := by
  rw [@LeftBrace.isTrivial_iff (ZMod (2 ^ 2)) (zmodSqLeftBrace 2)]
  intro h
  have h11 : (1 : ZMod (2 ^ 2)) + 1 + ((2 : ℕ) : ZMod (2 ^ 2)) * 1 * 1 = 1 + 1 := h 1 1
  revert h11
  decide

/-- The element $1$ generates the skew left brace $(\mathbb{Z}/4\mathbb{Z}, +, \circ)$. -/
theorem isGeneratorSkewBrace_one_zmodSqLeftBrace_two :
    @isGeneratorSkewBrace (ZMod (2 ^ 2))
      (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)) 1 := by
  let instSLB := @LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)
  let S := @SkewLeftBrace.Subbrace.closure (ZMod (2 ^ 2)) instSLB {1}
  let SA := @SkewLeftBrace.Subbrace.toAddSubgroup _ instSLB S
  have h0 : (0 : ZMod (2 ^ 2)) ∈ S :=
    (@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S 0).mp SA.zero_mem
  have h1 : (1 : ZMod (2 ^ 2)) ∈ S :=
    @SkewLeftBrace.Subbrace.subset_closure _ instSLB {1} 1 (Set.mem_singleton 1)
  have h2 : (2 : ZMod (2 ^ 2)) ∈ S := by
    have hadd : (1 : ZMod (2 ^ 2)) + 1 = 2 := by decide
    rw [← hadd]
    exact (@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S (1 + 1)).mp
      (SA.add_mem
        ((@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S 1).mpr h1)
        ((@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S 1).mpr h1))
  have h3 : (3 : ZMod (2 ^ 2)) ∈ S := by
    have hadd : (2 : ZMod (2 ^ 2)) + 1 = 3 := by decide
    rw [← hadd]
    exact (@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S (2 + 1)).mp
      (SA.add_mem
        ((@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S 2).mpr h2)
        ((@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S 1).mpr h1))
  refine @SkewLeftBrace.Subbrace.ext _ instSLB S ⊤ fun z ↦
    ⟨fun _ ↦ @SkewLeftBrace.Subbrace.mem_top _ instSLB z, fun _ ↦ ?_⟩
  have hz : ∀ w : ZMod (2 ^ 2), w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by decide
  rcases hz z with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- There exists a finite nontrivial non-trivial left brace $B$ admitting an indecomposable,
irreducible sub-$q$-cycle set $X$ that is a transitive cycle base of $B$, witnessing that $B$ is a
one-generator skew left brace. -/
theorem exists_nontrivial_oneGenerator_leftBrace_with_irreducible_cycleBase :
    ∃ (B : Type) (instLB : LeftBrace B) (_ : Finite B)
      (X : @SubQCycleSet B
        (@SkewLeftBrace.instQCycleSet B (@LeftBrace.toSkewLeftBrace B instLB))
        (@SkewLeftBrace.instIsRegular B (@LeftBrace.toSkewLeftBrace B instLB))),
      Nontrivial B ∧ ¬ @LeftBrace.IsTrivial B instLB ∧
        @IsTransitiveCycleBase B (@LeftBrace.toSkewLeftBrace B instLB) (X : Set B) ∧
        @IsIndecomposable X (@subQCycleSetInst B _ _ X) (@subQCycleSetRegular B _ _ X) ∧
        @IsIrreducibleQCycleSet X (@subQCycleSetInst B _ _ X) (@subQCycleSetRegular B _ _ X) ∧
        @isOneGeneratorSkewBrace B (@LeftBrace.toSkewLeftBrace B instLB) := by
  let instSLB := @LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)
  have hgen1 := isGeneratorSkewBrace_one_zmodSqLeftBrace_two
  have htcb := @isTransitiveCycleBase_orbit_of_generator (ZMod (2 ^ 2))
    instSLB inferInstance 1 hgen1
  let X := @IsTransitiveCycleBase.toSubQCycleSet (ZMod (2 ^ 2)) instSLB _ htcb
  have hind : @IsIndecomposable X
      (@subQCycleSetInst (ZMod (2 ^ 2))
        (@SkewLeftBrace.instQCycleSet _ instSLB)
        (@SkewLeftBrace.instIsRegular _ instSLB) X)
      (@subQCycleSetRegular (ZMod (2 ^ 2))
        (@SkewLeftBrace.instQCycleSet _ instSLB)
        (@SkewLeftBrace.instIsRegular _ instSLB) X) :=
    @IsTransitiveCycleBase.isIndecomposable (ZMod (2 ^ 2)) instSLB inferInstance _ htcb
  have hgen3 : @isGeneratorSkewBrace (ZMod (2 ^ 2)) instSLB 3 := by
    let S3 := @SkewLeftBrace.Subbrace.closure (ZMod (2 ^ 2)) instSLB {3}
    let S3A := @SkewLeftBrace.Subbrace.toAddSubgroup _ instSLB S3
    have h3 : (3 : ZMod (2 ^ 2)) ∈ S3 :=
      @SkewLeftBrace.Subbrace.subset_closure _ instSLB {3} 3 (Set.mem_singleton 3)
    have h1 : (1 : ZMod (2 ^ 2)) ∈ S3 := by
      have hneg : -(3 : ZMod (2 ^ 2)) = 1 := by decide
      rw [← hneg]
      exact (@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S3 (-3)).mp
        (S3A.neg_mem
          ((@SkewLeftBrace.Subbrace.mem_toAddSubgroup _ instSLB S3 3).mpr h3))
    have hle : @SkewLeftBrace.Subbrace.closure (ZMod (2 ^ 2)) instSLB {1} ≤ S3 :=
      (@SkewLeftBrace.Subbrace.closure_le (ZMod (2 ^ 2)) instSLB {1} S3).mpr
        (Set.singleton_subset_iff.mpr h1)
    rw [hgen1] at hle
    exact top_le_iff.mp hle
  have horb_odd : ∀ g ∈ @permGroup (ZMod (2 ^ 2))
        (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)))
        (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2))),
      ∀ y : ZMod (2 ^ 2), (y = 1 ∨ y = 3) ↔ (g y = 1 ∨ g y = 3) := by
    intro g hg
    refine Subgroup.closure_induction ?_ (fun _ ↦ Iff.rfl)
      (fun g₁ g₂ _ _ ih₁ ih₂ y ↦ (ih₂ y).trans (ih₁ (g₂ y)))
      (fun g₁ _ ih y ↦ by
        have hinv : g₁ (g₁⁻¹ y) = y := g₁.apply_symm_apply y
        simpa only [hinv] using (ih (g₁⁻¹ y)).symm) hg
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) y
    · change (y = 1 ∨ y = 3) ↔
        (-(-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) +
            ((-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) + y +
              ((2 : ℕ) : ZMod (2 ^ 2)) * (-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) * y) = 1 ∨
          -(-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) +
            ((-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) + y +
              ((2 : ℕ) : ZMod (2 ^ 2)) * (-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) * y) = 3)
      revert a y
      decide
    · have hd : @delta (ZMod (2 ^ 2))
          (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)))
          (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2))) a y =
          ((-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) + y +
            ((2 : ℕ) : ZMod (2 ^ 2)) * (-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) * y) -
          (-a + ((2 : ℕ) : ZMod (2 ^ 2)) * a * a) := rfl
      rw [hd]
      revert a y
      decide
  have hall : ∀ z ∈ X, @isGeneratorSkewBrace (ZMod (2 ^ 2))
      (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)) z := by
    rintro z ⟨g, rfl⟩
    have hz : g.1 1 = 1 ∨ g.1 1 = 3 := (horb_odd g.1 g.2 1).mp (Or.inl rfl)
    rcases hz with h | h
    · change @isGeneratorSkewBrace (ZMod (2 ^ 2))
        (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)) (g.1 1)
      rw [h]
      exact hgen1
    · change @isGeneratorSkewBrace (ZMod (2 ^ 2))
        (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)) (g.1 1)
      rw [h]
      exact hgen3
  have hirr := (@forall_oneGenSkewBrace_iff_transitiveCycleBase_irreducible (ZMod (2 ^ 2))
    (@LeftBrace.toSkewLeftBrace _ (zmodSqLeftBrace 2)) inferInstance X hind).mp hall
  exact ⟨ZMod (2 ^ 2), zmodSqLeftBrace 2, inferInstance, X,
    ⟨⟨0, 1, by decide⟩⟩, not_isTrivial_zmodSqLeftBrace_two, htcb, hind, hirr.2, ⟨1, hgen1⟩⟩

end Papers.arxiv_2506_12503
