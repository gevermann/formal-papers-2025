module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Koch, Paul J. Truman, "Constructing
   skew bracoids via abelian maps, and solutions to the {Y}ang-{B}axter equation",
   arXiv:2501.17624, https://arxiv.org/abs/2501.17624. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.SkewBrace.AbelianMap

/-!
# Core Skew Bracoid Infrastructure, Subgroup Bridge, and Commutator Criteria (`arXiv:2501.17624`)

This module supplies the skew bracoid definitions, subgroup transfer machinery, and commutator
criteria used across the formalization of Alan Koch and Paul J. Truman, *Constructing skew
bracoids via abelian maps, and solutions to the Yang--Baxter equation* (`arXiv:2501.17624`):

- Skew bracoids (`SkewBracoid`), Martin-Lyons--Truman strong left ideal quotients
  (`SkewBracoid.StrongLeftIdealQuotient`), and Colazzo--Koch--Martin-Lyons--Truman
  bracoids containing a skew brace (`SkewBracoid.ContainsBrace`) with their induced right
  non-degenerate set-theoretic Yang--Baxter solutions.
- Commutator subgroup condition $C_1$: $[G, \phi(H)] \le H$ (`commutatorPhiLe`), formalized
  elementwise as $g \phi(h) g^{-1} \phi(h)^{-1} \in H$, together with its basic properties for
  $\ker(\psi)$ and $\mathrm{fix}(\psi)$.
- Transferring a subgroup $H \le (G, \cdot)$ of the underlying group $G$ to an additive subgroup
  `addSubgroupOfDot` of `BiSkew ψ` = $(G, \cdot, \circ)$ and a multiplicative subgroup
  `subgroupOfSwapDot` of `BiSkewBrace.Swap (BiSkew ψ)` = $(G, \circ, \cdot)$.
- Constructing `SkewLeftBrace.Subbrace` objects `subbraceSwapOfCommutatorPhiLe` under
  $C_1 : [G, \phi(H)] \le H$ and `subbraceDotOfNormal` under $C_2 : H \trianglelefteq
  (G, \cdot)$.

## Main declarations

- `Papers.arxiv_2501_17624.SkewBracoid`,
  `Papers.arxiv_2501_17624.SkewBracoid.StrongLeftIdealQuotient`,
  `Papers.arxiv_2501_17624.SkewBracoid.ContainsBrace`: skew bracoids, strong left ideal
  quotients, and induced Yang--Baxter solutions.
- `Papers.arxiv_2501_17624.commutatorPhiLe`, `Papers.arxiv_2501_17624.commutatorPhiLe_iff`: the
  condition $C_1$: $[G, \phi(H)] \le H$.
- `Papers.arxiv_2501_17624.addSubgroupOfDot`, `Papers.arxiv_2501_17624.subgroupOfSwapDot`:
  lifting a subgroup $H \le (G, \cdot)$ to `BiSkew ψ` and `BiSkewBrace.Swap (BiSkew ψ)`.
- `Papers.arxiv_2501_17624.subbraceSwapOfCommutatorPhiLe`: constructing a
  `SkewLeftBrace.Subbrace` of `BiSkewBrace.Swap (BiSkew ψ)` under $[G, \phi(H)] \le H$.
- `Papers.arxiv_2501_17624.subbraceDotOfNormal`: constructing a `SkewLeftBrace.Subbrace` of
  `BiSkew ψ` under $H \trianglelefteq (G, \cdot)$.

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` (§1 setup: Theorems A, B, and C; §§2–4 subgroup/ideal
  infrastructure).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

namespace YangBaxter

variable {X : Type*}

/-- Left action of a map $R : X \times X \to X \times X$ on the first two factors of $X^3$. -/
def map12 (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((R (t.1, t.2.1)).1, (R (t.1, t.2.1)).2, t.2.2)

/-- Right action of a map $R : X \times X \to X \times X$ on the last two factors of $X^3$. -/
def map23 (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  (t.1, (R (t.2.1, t.2.2)).1, (R (t.2.1, t.2.2)).2)

@[simp]
theorem map12_apply (R : X × X → X × X) (x y z : X) :
    map12 R (x, y, z) = ((R (x, y)).1, (R (x, y)).2, z) := rfl

@[simp]
theorem map23_apply (R : X × X → X × X) (x y z : X) :
    map23 R (x, y, z) = (x, (R (y, z)).1, (R (y, z)).2) := rfl

/-- Left component $\lambda_x(y) = R(x, y)_1$ of a set-theoretic Yang--Baxter map. -/
def ybeLeft (R : X × X → X × X) (x y : X) : X :=
  (R (x, y)).1

/-- Right component $\rho_y(x) = R(x, y)_2$ of a set-theoretic Yang--Baxter map. -/
def ybeRight (R : X × X → X × X) (y x : X) : X :=
  (R (x, y)).2

/-- A map $R : X \times X \to X \times X$ is a set-theoretic solution to the Yang--Baxter equation
if $R_{12} \circ R_{23} \circ R_{12} = R_{23} \circ R_{12} \circ R_{23}$ on $X^3$. -/
def IsYBESolution (R : X × X → X × X) : Prop :=
  map12 R ∘ map23 R ∘ map12 R = map23 R ∘ map12 R ∘ map23 R

/-- Elementwise characterization of `IsYBESolution`. -/
theorem isYBESolution_iff_forall (R : X × X → X × X) :
    IsYBESolution R ↔
      ∀ x y z : X,
        map12 R (map23 R (map12 R (x, y, z))) = map23 R (map12 R (map23 R (x, y, z))) :=
  ⟨fun h x y z ↦ congrFun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- A set-theoretic solution $R$ to the Yang--Baxter equation is *right non-degenerate* if
$\rho_y : x \mapsto R(x, y)_2$ is bijective for every $y \in X$. -/
def IsRightNondegenerateYBESolution (R : X × X → X × X) : Prop :=
  IsYBESolution R ∧ ∀ y : X, Function.Bijective (ybeRight R y)

/-- Expansion of `IsRightNondegenerateYBESolution`. -/
theorem isRightNondegenerateYBESolution_iff (R : X × X → X × X) :
    IsRightNondegenerateYBESolution R ↔
      IsYBESolution R ∧ ∀ y : X, Function.Bijective (ybeRight R y) := Iff.rfl

/-- A set-theoretic solution $R$ to the Yang--Baxter equation is *left non-degenerate* if
$\lambda_x : y \mapsto R(x, y)_1$ is bijective for every $x \in X$. -/
def IsLeftNondegenerateYBESolution (R : X × X → X × X) : Prop :=
  IsYBESolution R ∧ ∀ x : X, Function.Bijective (ybeLeft R x)

/-- Expansion of `IsLeftNondegenerateYBESolution`. -/
theorem isLeftNondegenerateYBESolution_iff (R : X × X → X × X) :
    IsLeftNondegenerateYBESolution R ↔
      IsYBESolution R ∧ ∀ x : X, Function.Bijective (ybeLeft R x) := Iff.rfl

end YangBaxter

section SkewBracoidCore

/-- A *skew bracoid* $(G, \cdot, N, +, \odot)$ consists of a multiplicative group $G$, an additive
group $N$, and a transitive left action $\odot$ of $G$ on $N$ satisfying the bracoid relation
$g \odot (\eta + \mu) = (g \odot \eta) - (g \odot 0) + (g \odot \mu)$
(Martin-Lyons and Truman, 2024). -/
class SkewBracoid (G : Type*) (N : Type*) [Group G] [AddGroup N] extends MulAction G N where
  isPretransitive : MulAction.IsPretransitive G N
  smul_add : ∀ (g : G) (η μ : N), g • (η + μ) = (g • η) - (g • 0) + (g • μ)

namespace SkewBracoid

/-- The action kernel of a skew bracoid $(G, \cdot, N, +, \odot)$: the normal subgroup of elements
of $G$ acting trivially on $N$. -/
def actionKer (G : Type*) (N : Type*) [Group G] [AddGroup N] [SkewBracoid G N] : Subgroup G where
  carrier := {g : G | ∀ x : N, g • x = x}
  one_mem' x := one_smul G x
  mul_mem' {a b} ha hb x := by rw [mul_smul, hb x, ha x]
  inv_mem' {a} ha x := by
    have h := ha (a⁻¹ • x)
    rw [smul_inv_smul] at h
    exact h.symm

section ActionKernel

variable {G : Type*} {N : Type*} [Group G] [AddGroup N] [SkewBracoid G N]

private def gammaFun (g : G) (η : N) : N :=
  -(g • (0 : N)) + g • η

private theorem gammaFun_zero (g : G) : gammaFun g (0 : N) = 0 :=
  neg_add_cancel (g • (0 : N))

private theorem gammaFun_add (g : G) (η μ : N) :
    gammaFun g (η + μ) = gammaFun g η + gammaFun g μ := by
  unfold gammaFun
  rw [SkewBracoid.smul_add g η μ, sub_eq_add_neg]
  simp only [add_assoc]

private theorem gammaFun_neg (g : G) (η : N) :
    gammaFun g (-η) = -gammaFun g η := by
  have h := gammaFun_add g η (-η)
  rw [add_neg_cancel, gammaFun_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem gammaFun_mul (g h : G) (η : N) :
    gammaFun (g * h) η = gammaFun g (gammaFun h η) := by
  have hinner : gammaFun h η = -(h • (0 : N)) + h • η := rfl
  rw [hinner, gammaFun_add, gammaFun_neg]
  unfold gammaFun
  rw [neg_add_rev, neg_neg, mul_smul, mul_smul]
  calc
    -(g • (h • (0 : N))) + g • (h • η)
        = -(g • (h • (0 : N))) + ((g • (0 : N) + -(g • (0 : N))) + g • (h • η)) := by
          rw [add_neg_cancel, zero_add]
    _ = (-(g • (h • (0 : N))) + g • (0 : N)) + (-(g • (0 : N)) + g • (h • η)) := by
          simp only [add_assoc]

private theorem smul_zero_mul (a b : G) :
    (a * b) • (0 : N) = a • (0 : N) + gammaFun a (b • (0 : N)) := by
  unfold gammaFun
  rw [mul_smul, ← add_assoc, add_neg_cancel, zero_add]

private theorem gammaFun_inv_smul_zero (g : G) :
    gammaFun g⁻¹ (g • (0 : N)) = -(g⁻¹ • (0 : N)) := by
  unfold gammaFun
  rw [inv_smul_smul, add_zero]

end ActionKernel

/-- Quotient additive group $B / S$ of a skew left brace $B$ by a strong left ideal $S$,
carrying the Martin-Lyons--Truman skew bracoid action $g \odot (x + S) = (g x) + S$. -/
structure StrongLeftIdealQuotient {B : Type*} [SkewLeftBrace B]
    (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) where
  ofQuot ::
  toQuot : B ⧸ S.toAddSubgroup

namespace StrongLeftIdealQuotient

variable {B : Type*} [SkewLeftBrace B]

/-- Canonical quotient map $B \to B / S$. -/
def mk (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) (x : B) :
    StrongLeftIdealQuotient S hS :=
  ⟨QuotientAddGroup.mk x⟩

/-- Surjectivity of the quotient map `StrongLeftIdealQuotient.mk`. -/
theorem mk_surjective {S : SkewLeftBrace.Subbrace B} {hS : S.IsStrongLeftIdeal} :
    Function.Surjective (mk S hS) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨x, rfl⟩

/-- Equality criterion in `StrongLeftIdealQuotient`: $\overline{x} = \overline{y} \iff -x + y
\in S$. -/
theorem mk_eq_iff {S : SkewLeftBrace.Subbrace B} {hS : S.IsStrongLeftIdeal} {x y : B} :
    mk S hS x = mk S hS y ↔ -x + y ∈ S := by
  constructor
  · intro h
    exact QuotientAddGroup.eq.mp (congrArg toQuot h)
  · intro h
    exact congrArg ofQuot (QuotientAddGroup.eq.mpr h)

instance instAddGroup (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) :
    AddGroup (StrongLeftIdealQuotient S hS) := by
  have : S.toAddSubgroup.Normal := hS.addNormal
  exact
    { add := fun a b ↦ ⟨a.toQuot + b.toQuot⟩
      zero := ⟨0⟩
      neg := fun a ↦ ⟨-a.toQuot⟩
      sub := fun a b ↦ ⟨a.toQuot - b.toQuot⟩
      nsmul := fun n a ↦ ⟨n • a.toQuot⟩
      zsmul := fun n a ↦ ⟨n • a.toQuot⟩
      add_assoc := fun a b c ↦ congrArg ofQuot (add_assoc _ _ _)
      zero_add := fun a ↦ congrArg ofQuot (zero_add _)
      add_zero := fun a ↦ congrArg ofQuot (add_zero _)
      nsmul_zero := fun a ↦ congrArg ofQuot (AddMonoid.nsmul_zero _)
      nsmul_succ := fun n a ↦ congrArg ofQuot (AddMonoid.nsmul_succ n _)
      zsmul_zero' := fun a ↦ congrArg ofQuot (SubNegMonoid.zsmul_zero' _)
      zsmul_succ' := fun n a ↦ congrArg ofQuot (SubNegMonoid.zsmul_succ' n _)
      zsmul_neg' := fun n a ↦ congrArg ofQuot (SubNegMonoid.zsmul_neg' n _)
      neg_add_cancel := fun a ↦ congrArg ofQuot (neg_add_cancel _)
      sub_eq_add_neg := fun a b ↦ congrArg ofQuot (sub_eq_add_neg _ _) }

/-- Left action $g \odot (x + S) = (g x) + S$ on `StrongLeftIdealQuotient S hS`. -/
def smulAux {S : SkewLeftBrace.Subbrace B} {hS : S.IsStrongLeftIdeal}
    (g : B) (q : StrongLeftIdealQuotient S hS) : StrongLeftIdealQuotient S hS :=
  ⟨Quotient.liftOn q.toQuot (fun x ↦ QuotientAddGroup.mk (g * x)) fun x y hrel ↦ by
    have hxy : -x + y ∈ S := QuotientAddGroup.leftRel_apply.mp hrel
    have hmul : x⁻¹ * y ∈ S :=
      (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mpr hxy
    have hgx : (g * x)⁻¹ * (g * y) ∈ S := by
      have heq : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
      exact heq ▸ hmul
    have hadd : -(g * x) + (g * y) ∈ S :=
      (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mp hgx
    exact QuotientAddGroup.eq.mpr hadd⟩

private theorem brace_mul_zero (g : B) : g * (0 : B) = g := by
  have h := SkewLeftBrace.mul_add g (0 : B) 0
  rw [add_zero, sub_eq_add_neg] at h
  have h1 : (0 : B) = -g + g * (0 : B) := by
    calc
      (0 : B) = -(g * (0 : B)) + g * (0 : B) := (neg_add_cancel _).symm
      _ = -(g * (0 : B)) + ((g * (0 : B) + -g) + g * (0 : B)) := by rw [← h]
      _ = ((-(g * (0 : B)) + g * (0 : B)) + -g) + g * (0 : B) := by
        rw [← add_assoc, ← add_assoc]
      _ = -g + g * (0 : B) := by rw [neg_add_cancel, zero_add]
  calc
    g * (0 : B) = g + (-g + g * (0 : B)) := by rw [← add_assoc, add_neg_cancel, zero_add]
    _ = g + 0 := by rw [← h1]
    _ = g := add_zero g

/-- Martin-Lyons--Truman (Prop. 2.4): for any strong left ideal $S$ of a skew left brace $B$,
$(B, \cdot, B/S, +, \odot)$ with $g \odot (x + S) = (gx) + S$ is a skew bracoid. -/
instance instSkewBracoid (S : SkewLeftBrace.Subbrace B) (hS : S.IsStrongLeftIdeal) :
    SkewBracoid B (StrongLeftIdealQuotient S hS) where
  smul := smulAux
  one_smul q := by
    obtain ⟨x, rfl⟩ := mk_surjective q
    change mk S hS (1 * x) = mk S hS x
    rw [one_mul]
  mul_smul g h q := by
    obtain ⟨x, rfl⟩ := mk_surjective q
    change mk S hS ((g * h) * x) = mk S hS (g * (h * x))
    rw [mul_assoc]
  isPretransitive := @MulAction.IsPretransitive.mk B (StrongLeftIdealQuotient S hS) ⟨smulAux⟩
    fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := mk_surjective q₁
      obtain ⟨y, rfl⟩ := mk_surjective q₂
      refine ⟨y * x⁻¹, ?_⟩
      change mk S hS (y * x⁻¹ * x) = mk S hS y
      rw [inv_mul_cancel_right]
  smul_add g q₁ q₂ := by
    have : S.toAddSubgroup.Normal := hS.addNormal
    obtain ⟨η, rfl⟩ := mk_surjective q₁
    obtain ⟨μ, rfl⟩ := mk_surjective q₂
    have hbr : g * (η + μ) = g * η - g * (0 : B) + g * μ := by
      rw [brace_mul_zero, SkewLeftBrace.mul_add]
    change ofQuot (QuotientAddGroup.mk' S.toAddSubgroup (g * (η + μ))) =
      ofQuot (QuotientAddGroup.mk' S.toAddSubgroup (g * η) -
        QuotientAddGroup.mk' S.toAddSubgroup (g * (0 : B)) +
        QuotientAddGroup.mk' S.toAddSubgroup (g * μ))
    rw [hbr, map_add, map_sub]

private theorem actionKer_le_toSubgroup {S : SkewLeftBrace.Subbrace B}
    {hS : S.IsStrongLeftIdeal} :
    SkewBracoid.actionKer B (StrongLeftIdealQuotient S hS) ≤ S.toSubgroup := by
  intro g hg
  have h0 : g • mk S hS 0 = mk S hS 0 := hg (mk S hS 0)
  change mk S hS (g * 0) = mk S hS 0 at h0
  rw [brace_mul_zero, mk_eq_iff, add_zero] at h0
  have hmem : g ∈ S.toAddSubgroup := by
    have := S.toAddSubgroup.neg_mem h0
    rwa [neg_neg] at this
  exact hmem

/-- A strong left ideal $S$ of a skew left brace $B$ is a two-sided ideal if and only if $S$ acts
trivially on $B / S$ (i.e., $S \le \mathrm{actionKer}(B, B/S)$). -/
theorem isIdeal_iff_toSubgroup_le_actionKer {S : SkewLeftBrace.Subbrace B}
    {hS : S.IsStrongLeftIdeal} :
    S.IsIdeal ↔ S.toSubgroup ≤ SkewBracoid.actionKer B (StrongLeftIdealQuotient S hS) := by
  rw [SkewLeftBrace.Subbrace.isIdeal_iff]
  constructor
  · rintro ⟨_, hN⟩ g hg q
    obtain ⟨x, rfl⟩ := mk_surjective q
    change mk S hS (g * x) = mk S hS x
    rw [mk_eq_iff]
    refine (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mp ?_
    have hconj : x⁻¹ * g⁻¹ * (x⁻¹)⁻¹ ∈ S.toSubgroup :=
      hN.conj_mem g⁻¹ (S.toSubgroup.inv_mem hg) x⁻¹
    rw [inv_inv] at hconj
    have heq : (g * x)⁻¹ * x = x⁻¹ * g⁻¹ * x := by group
    exact heq ▸ hconj
  · intro hle
    refine ⟨hS, ⟨fun h hh g ↦ ?_⟩⟩
    have hact := hle (S.toSubgroup.inv_mem hh) (mk S hS g⁻¹)
    change mk S hS (h⁻¹ * g⁻¹) = mk S hS g⁻¹ at hact
    rw [mk_eq_iff] at hact
    have hmul := (SkewLeftBrace.Subbrace.inv_mul_mem_iff_neg_add_mem hS.isLeftIdeal).mpr hact
    have heq : (h⁻¹ * g⁻¹)⁻¹ * g⁻¹ = g * h * g⁻¹ := by group
    exact heq ▸ hmul

/-- When $S$ is a two-sided ideal of a skew left brace $B$, the action kernel of the quotient
bracoid $(B, \cdot, B/S, +, \odot)$ equals $S$. -/
theorem actionKer_eq_toSubgroup_of_isIdeal {S : SkewLeftBrace.Subbrace B}
    {hS : S.IsStrongLeftIdeal} (hI : S.IsIdeal) :
    SkewBracoid.actionKer B (StrongLeftIdealQuotient S hS) = S.toSubgroup :=
  le_antisymm actionKer_le_toSubgroup (isIdeal_iff_toSubgroup_le_actionKer.mp hI)

end StrongLeftIdealQuotient

/-- A skew bracoid $(G, \cdot, N, +, \odot)$ *contains a skew brace* if there is a subgroup
$K \le G$ whose orbit map $k \mapsto k \odot 0$ is a bijection $K \xrightarrow{\sim} N$
(Colazzo--Koch--Martin-Lyons--Truman, 2024). -/
structure ContainsBrace (G : Type*) (N : Type*) [Group G] [AddGroup N] [SkewBracoid G N] where
  sub : Subgroup G
  bijective_orbit : Function.Bijective (fun k : sub ↦ (k : G) • (0 : N))

namespace ContainsBrace

variable {G : Type*} {N : Type*} [Group G] [AddGroup N] [SkewBracoid G N]
variable (C : ContainsBrace G N)

/-- Section $s : N \to G$ sending $y \in N$ to the unique $k \in K$ with $k \odot 0 = y$. -/
noncomputable def sectionFun (y : N) : G :=
  ((Equiv.ofBijective (fun k : C.sub ↦ (k : G) • (0 : N)) C.bijective_orbit).symm y : G)

private theorem sectionFun_mem (y : N) : C.sectionFun y ∈ C.sub :=
  ((Equiv.ofBijective (fun k : C.sub ↦ (k : G) • (0 : N)) C.bijective_orbit).symm y).2

private theorem sectionFun_smul_zero (y : N) : C.sectionFun y • (0 : N) = y :=
  (Equiv.ofBijective (fun k : C.sub ↦ (k : G) • (0 : N)) C.bijective_orbit).apply_symm_apply y

/-- Characterization of `sectionFun`: for $k \in K$, $k \odot 0 = y \iff k = s(y)$. -/
theorem eq_sectionFun_iff {k : G} (hk : k ∈ C.sub) {y : N} :
    k • (0 : N) = y ↔ k = C.sectionFun y := by
  let e := Equiv.ofBijective (fun u : C.sub ↦ (u : G) • (0 : N)) C.bijective_orbit
  constructor
  · intro h
    have he : e ⟨k, hk⟩ = y := h
    have hsymm : (⟨k, hk⟩ : C.sub) = e.symm y := (e.eq_symm_apply).mpr he
    exact congrArg Subtype.val hsymm
  · rintro rfl
    exact C.sectionFun_smul_zero y

private theorem eq_of_mem_of_smul_zero_eq {a b : G} (ha : a ∈ C.sub) (hb : b ∈ C.sub)
    (h : a • (0 : N) = b • (0 : N)) : a = b := by
  have heq : (⟨a, ha⟩ : C.sub) = ⟨b, hb⟩ := C.bijective_orbit.1 h
  exact congrArg Subtype.val heq

/-- Left component $\lambda_x(y) = s(-(x \odot 0) + x \odot (y \odot 0))$ of the associated
Yang--Baxter solution. -/
noncomputable def lambdaFun (x y : G) : G :=
  C.sectionFun (-(x • (0 : N)) + x • (y • (0 : N)))

/-- Definitional expansion of `ContainsBrace.lambdaFun`. -/
theorem lambdaFun_apply (x y : G) :
    C.lambdaFun x y = C.sectionFun (-(x • (0 : N)) + x • (y • (0 : N))) := rfl

/-- Right component $\rho_y(x) = \lambda_x(y)^{-1} x y$ of the associated Yang--Baxter solution.
-/
noncomputable def rhoFun (y x : G) : G :=
  (C.lambdaFun x y)⁻¹ * x * y

/-- Definitional expansion of `ContainsBrace.rhoFun`. -/
theorem rhoFun_apply (y x : G) :
    C.rhoFun y x = (C.lambdaFun x y)⁻¹ * x * y := rfl

/-- The set-theoretic Yang--Baxter map $R(x, y) = (\lambda_x(y), \rho_y(x))$ produced by a skew
bracoid containing a skew brace. -/
noncomputable def ybeMap (p : G × G) : G × G :=
  (C.lambdaFun p.1 p.2, C.rhoFun p.2 p.1)

private theorem lambdaFun_mem (x y : G) : C.lambdaFun x y ∈ C.sub :=
  C.sectionFun_mem _

private theorem lambdaFun_smul_zero (x y : G) :
    C.lambdaFun x y • (0 : N) = gammaFun x (y • (0 : N)) :=
  C.sectionFun_smul_zero _

private theorem lambdaFun_mul_rhoFun (x y : G) :
    C.lambdaFun x y * C.rhoFun y x = x * y := by
  rw [rhoFun_apply]
  group

/-- Colazzo--Koch--Martin-Lyons--Truman (2024, Prop. 4.2): a skew bracoid containing a skew brace
induces a right non-degenerate set-theoretic solution to the Yang--Baxter equation on $G$. -/
theorem isRightNondegenerateYBESolution_ybeMap :
    YangBaxter.IsRightNondegenerateYBESolution C.ybeMap := by
  rw [YangBaxter.isRightNondegenerateYBESolution_iff, YangBaxter.isYBESolution_iff_forall]
  constructor
  · intro x y z
    have h1 : C.lambdaFun (C.lambdaFun x y) (C.lambdaFun (C.rhoFun y x) z) =
        C.lambdaFun x (C.lambdaFun y z) := by
      apply C.eq_of_mem_of_smul_zero_eq (C.lambdaFun_mem _ _) (C.lambdaFun_mem _ _)
      rw [C.lambdaFun_smul_zero, C.lambdaFun_smul_zero, C.lambdaFun_smul_zero,
        C.lambdaFun_smul_zero, ← gammaFun_mul, ← gammaFun_mul, C.lambdaFun_mul_rhoFun]
    have hstep : ∀ a b c : G,
        (C.lambdaFun a b * C.lambdaFun (C.rhoFun b a) c) • (0 : N) =
          gammaFun a ((b * c) • (0 : N)) := fun a b c ↦ by
      rw [smul_zero_mul, C.lambdaFun_smul_zero a b, C.lambdaFun_smul_zero (C.rhoFun b a) c,
        ← gammaFun_mul, C.lambdaFun_mul_rhoFun a b, gammaFun_mul a b, ← gammaFun_add,
        ← smul_zero_mul]
    have hprod : C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z =
        C.lambdaFun x (C.lambdaFun y z) *
          C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) := by
      apply C.eq_of_mem_of_smul_zero_eq
        (C.sub.mul_mem (C.lambdaFun_mem _ _) (C.lambdaFun_mem _ _))
        (C.sub.mul_mem (C.lambdaFun_mem _ _) (C.lambdaFun_mem _ _))
      rw [hstep x y z, hstep x (C.lambdaFun y z) (C.rhoFun z y), C.lambdaFun_mul_rhoFun y z]
    have h3 : C.rhoFun z (C.rhoFun y x) =
        C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) := by
      have hL : C.rhoFun z (C.rhoFun y x) =
          (C.lambdaFun x y * C.lambdaFun (C.rhoFun y x) z)⁻¹ * (x * y * z) := by
        rw [rhoFun_apply, rhoFun_apply, mul_inv_rev]
        group
      have hR : C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) =
          (C.lambdaFun x (C.lambdaFun y z) *
            C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y))⁻¹ * (x * y * z) := by
        have hxy : x * y * z = x * C.lambdaFun y z * C.rhoFun z y := by
          rw [mul_assoc x y z, mul_assoc x (C.lambdaFun y z), C.lambdaFun_mul_rhoFun]
        rw [rhoFun_apply, rhoFun_apply, mul_inv_rev, hxy]
        group
      rw [hL, hR, hprod]
    have h2 : C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) =
        C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) := by
      have hL : C.lambdaFun (C.lambdaFun x y) (C.lambdaFun (C.rhoFun y x) z) *
          C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) *
          C.rhoFun z (C.rhoFun y x) = x * y * z := by
        rw [C.lambdaFun_mul_rhoFun, mul_assoc, C.lambdaFun_mul_rhoFun, ← mul_assoc,
          C.lambdaFun_mul_rhoFun]
      have hR : C.lambdaFun x (C.lambdaFun y z) *
          C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) *
          C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) = x * y * z := by
        rw [mul_assoc, C.lambdaFun_mul_rhoFun, ← mul_assoc, C.lambdaFun_mul_rhoFun,
          mul_assoc, C.lambdaFun_mul_rhoFun, ← mul_assoc]
      have heq : C.lambdaFun x (C.lambdaFun y z) *
          C.rhoFun (C.lambdaFun (C.rhoFun y x) z) (C.lambdaFun x y) *
          C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) =
          C.lambdaFun x (C.lambdaFun y z) *
          C.lambdaFun (C.rhoFun (C.lambdaFun y z) x) (C.rhoFun z y) *
          C.rhoFun (C.rhoFun z y) (C.rhoFun (C.lambdaFun y z) x) := by
        rw [hR, ← h1, ← h3, hL]
      exact mul_left_cancel (mul_right_cancel heq)
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, ybeMap]
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro y
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w ↦ (C.sectionFun (-gammaFun (w * y⁻¹) (y • (0 : N))))⁻¹ * w * y⁻¹,
       fun x ↦ ?_, fun w ↦ ?_⟩
    · change (C.sectionFun (-gammaFun (C.rhoFun y x * y⁻¹) (y • (0 : N))))⁻¹ *
        C.rhoFun y x * y⁻¹ = x
      have hwy : C.rhoFun y x * y⁻¹ = (C.lambdaFun x y)⁻¹ * x := by
        rw [rhoFun_apply]; group
      have hsec : C.sectionFun (-gammaFun (C.rhoFun y x * y⁻¹) (y • (0 : N))) =
          (C.lambdaFun x y)⁻¹ := by
        symm
        refine (C.eq_sectionFun_iff (C.sub.inv_mem (C.lambdaFun_mem x y))).mp ?_
        rw [hwy, gammaFun_mul, ← C.lambdaFun_smul_zero, gammaFun_inv_smul_zero, neg_neg]
      rw [hsec, inv_inv, mul_assoc, hwy]
      group
    · let u : G := C.sectionFun (-gammaFun (w * y⁻¹) (y • (0 : N)))
      have hu : u ∈ C.sub := C.sectionFun_mem _
      have hu0 : u • (0 : N) = -gammaFun (w * y⁻¹) (y • (0 : N)) := C.sectionFun_smul_zero _
      change C.rhoFun y (u⁻¹ * w * y⁻¹) = w
      have hlam : C.lambdaFun (u⁻¹ * w * y⁻¹) y = u⁻¹ := by
        apply C.eq_of_mem_of_smul_zero_eq (C.lambdaFun_mem _ _) (C.sub.inv_mem hu)
        rw [C.lambdaFun_smul_zero, mul_assoc u⁻¹ w y⁻¹, gammaFun_mul]
        have hneg : gammaFun (w * y⁻¹) (y • (0 : N)) = -(u • (0 : N)) := by
          rw [hu0, neg_neg]
        rw [hneg, gammaFun_neg, gammaFun_inv_smul_zero, neg_neg]
      rw [rhoFun_apply, hlam, inv_inv]
      group

end ContainsBrace

end SkewBracoid

end SkewBracoidCore

section CommutatorCondition

variable {G : Type*} [Group G]

/-- Commutator subgroup condition $[G, \phi(H)] \le H$, formalized elementwise as
$g \cdot \phi(h) \cdot g^{-1} \cdot \phi(h)^{-1} \in H$ for all $g \in G$ and $h \in H$. -/
def commutatorPhiLe (ψ : AbelianMap G G) (H : Subgroup G) : Prop :=
  ∀ g : G, ∀ h ∈ H, g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ ∈ H

/-- Definitional equality for `commutatorPhiLe`. -/
theorem commutatorPhiLe_def (ψ : AbelianMap G G) (H : Subgroup G) :
    commutatorPhiLe ψ H = ∀ g : G, ∀ h ∈ H, g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ ∈ H := rfl

@[simp, grind =]
theorem commutatorPhiLe_iff (ψ : AbelianMap G G) (H : Subgroup G) :
    commutatorPhiLe ψ H ↔ ∀ g : G, ∀ h ∈ H, g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ ∈ H := Iff.rfl

/-- Equivalent commutator orientation: $[G, \phi(H)] \le H$ if and only if
$[\phi(h), g] = \phi(h) g \phi(h)^{-1} g^{-1} \in H$ for all $g \in G$ and $h \in H$. -/
theorem commutatorPhiLe_iff_inv (ψ : AbelianMap G G) (H : Subgroup G) :
    commutatorPhiLe ψ H ↔ ∀ g : G, ∀ h ∈ H, ψ.phi h * g * (ψ.phi h)⁻¹ * g⁻¹ ∈ H := by
  constructor
  · intro hC g h hh
    have h1 := H.inv_mem (hC g h hh)
    have heq : (g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹)⁻¹ = ψ.phi h * g * (ψ.phi h)⁻¹ * g⁻¹ := by
      group
    exact heq ▸ h1
  · intro hC g h hh
    have h1 := H.inv_mem (hC g h hh)
    have heq : (ψ.phi h * g * (ψ.phi h)⁻¹ * g⁻¹)⁻¹ = g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹ := by
      group
    exact heq ▸ h1

/-- Normal subgroup $H = \ker(\psi)$ always satisfies $[G, \phi(H)] \le H$. -/
theorem commutatorPhiLe_ker (ψ : AbelianMap G G) :
    commutatorPhiLe ψ ψ.toMonoidHom.ker := by
  intro g h _
  change ψ (g * ψ.phi h * g⁻¹ * (ψ.phi h)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ψ.comm g (ψ.phi h)]
  group

/-- The fixed-point subgroup $\mathrm{fix}(\psi)$ satisfies $\phi(H) = \{1\}$, hence
$[G, \phi(\mathrm{fix}(\psi))] \le \mathrm{fix}(\psi)$. -/
theorem commutatorPhiLe_fixedSubgroup (ψ : AbelianMap G G) :
    commutatorPhiLe ψ ψ.fixedSubgroup := by
  intro g h hh
  rw [mem_fixedSubgroup] at hh
  have hphi : ψ.phi h = 1 := (ψ.phi_eq_one_iff h).mpr hh
  rw [hphi]
  simp only [mul_one, mul_inv_cancel, inv_one, ψ.fixedSubgroup.one_mem]

end CommutatorCondition

section BiSkewSubgroups

variable {G : Type*} [Group G] {ψ : AbelianMap G G}

/-- Lift a subgroup $H \le (G, \cdot)$ to an additive subgroup of `BiSkew ψ` = $(G, \cdot, \circ)$.
-/
def addSubgroupOfDot (ψ : AbelianMap G G) (H : Subgroup G) : AddSubgroup (BiSkew ψ) where
  carrier := {x : BiSkew ψ | x.val ∈ H}
  zero_mem' := H.one_mem
  add_mem' ha hb := H.mul_mem ha hb
  neg_mem' ha := H.inv_mem ha

@[simp, grind =]
theorem mem_addSubgroupOfDot (H : Subgroup G) (x : BiSkew ψ) :
    x ∈ addSubgroupOfDot ψ H ↔ x.val ∈ H := Iff.rfl

/-- Lift a subgroup $H \le (G, \cdot)$ to a multiplicative subgroup of
`BiSkewBrace.Swap (BiSkew ψ)` = $(G, \circ, \cdot)$. -/
def subgroupOfSwapDot (ψ : AbelianMap G G) (H : Subgroup G) :
    Subgroup (BiSkewBrace.Swap (BiSkew ψ)) where
  carrier := {x : BiSkewBrace.Swap (BiSkew ψ) | x.val.val ∈ H}
  one_mem' := H.one_mem
  mul_mem' ha hb := H.mul_mem ha hb
  inv_mem' ha := H.inv_mem ha

@[simp, grind =]
theorem mem_subgroupOfSwapDot (H : Subgroup G) (x : BiSkewBrace.Swap (BiSkew ψ)) :
    x ∈ subgroupOfSwapDot ψ H ↔ x.val.val ∈ H := Iff.rfl

/-- If $[G, \phi(H)] \le H$, then $H$ is closed under the Koch circle operation $\circ$. -/
theorem circle_mul_mem_of_commutatorPhiLe {H : Subgroup G} (hC : commutatorPhiLe ψ H)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    ψ.circleMul h₁ h₂ ∈ H := by
  have h1 : ψ.phi h₁ * h₂ * (ψ.phi h₁)⁻¹ * h₂⁻¹ ∈ H :=
    (commutatorPhiLe_iff_inv ψ H).mp hC h₂ h₁ hh₁
  have h2 := H.mul_mem (H.mul_mem h1 hh₂) hh₁
  have heq : ψ.phi h₁ * h₂ * (ψ.phi h₁)⁻¹ * h₂⁻¹ * h₂ * h₁ = ψ.circleMul h₁ h₂ := by
    rw [circleMul_eq_phi_mul, phi_apply, map_inv, mul_inv_rev, inv_inv]
    group
  exact heq ▸ h2

/-- If $[G, \phi(H)] \le H$, then $H$ is closed under circle inversion $\overline{h}$. -/
theorem circle_inv_mem_of_commutatorPhiLe {H : Subgroup G} (hC : commutatorPhiLe ψ H)
    {h : G} (hh : h ∈ H) :
    ψ.circleInv h ∈ H := by
  have h1 := hC ((ψ.phi h)⁻¹ * h⁻¹) h hh
  have h2 := H.mul_mem h1 (H.inv_mem hh)
  have heq : ((ψ.phi h)⁻¹ * h⁻¹) * ψ.phi h * ((ψ.phi h)⁻¹ * h⁻¹)⁻¹ * (ψ.phi h)⁻¹ * h⁻¹ =
      ψ.circleInv h := by
    rw [circleInv_eq_phi_inv_mul, phi_apply, map_inv]
    group
  exact heq ▸ h2

/-- Under $[G, \phi(H)] \le H$, $H$ is a subbrace of $(G, \circ, \cdot)$ =
`BiSkewBrace.Swap (BiSkew ψ)`. -/
def subbraceSwapOfCommutatorPhiLe (ψ : AbelianMap G G) (H : Subgroup G)
    (hC : commutatorPhiLe ψ H) :
    SkewLeftBrace.Subbrace (BiSkewBrace.Swap (BiSkew ψ)) where
  carrier := {x : BiSkewBrace.Swap (BiSkew ψ) | x.val.val ∈ H}
  zero_mem' := H.one_mem
  add_mem' ha hb := circle_mul_mem_of_commutatorPhiLe hC ha hb
  neg_mem' ha := circle_inv_mem_of_commutatorPhiLe hC ha
  mul_mem' ha hb := H.mul_mem ha hb
  inv_mem' ha := H.inv_mem ha

@[simp, grind =]
theorem mem_subbraceSwapOfCommutatorPhiLe (H : Subgroup G) (hC : commutatorPhiLe ψ H)
    (x : BiSkewBrace.Swap (BiSkew ψ)) :
    x ∈ subbraceSwapOfCommutatorPhiLe ψ H hC ↔ x.val.val ∈ H := Iff.rfl

/-- If $H \trianglelefteq (G, \cdot)$, then $H$ is closed under the Koch circle operation
$\circ$. -/
theorem circle_mul_mem_of_normal {H : Subgroup G} (hN : H.Normal) {h₁ h₂ : G}
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    ψ.circleMul h₁ h₂ ∈ H := by
  have hc : ψ h₁⁻¹ * h₂ * (ψ h₁⁻¹)⁻¹ ∈ H := hN.conj_mem h₂ hh₂ (ψ h₁⁻¹)
  have h1 := H.mul_mem hh₁ hc
  have heq : h₁ * (ψ h₁⁻¹ * h₂ * (ψ h₁⁻¹)⁻¹) = ψ.circleMul h₁ h₂ := by
    rw [circleMul_apply, map_inv, inv_inv]; group
  exact heq ▸ h1

/-- If $H \trianglelefteq (G, \cdot)$, then $H$ is closed under circle inversion $\overline{h}$. -/
theorem circle_inv_mem_of_normal {H : Subgroup G} (hN : H.Normal) {h : G} (hh : h ∈ H) :
    ψ.circleInv h ∈ H := by
  have hc : ψ h * h⁻¹ * (ψ h)⁻¹ ∈ H := hN.conj_mem h⁻¹ (H.inv_mem hh) (ψ h)
  have heq : ψ h * h⁻¹ * (ψ h)⁻¹ = ψ.circleInv h := by
    rw [circleInv_apply, map_inv]
  exact heq ▸ hc

/-- For any normal subgroup $H \trianglelefteq (G, \cdot)$, $H$ is a subbrace of
`BiSkew ψ` = $(G, \cdot, \circ)$. -/
def subbraceDotOfNormal (ψ : AbelianMap G G) (H : Subgroup G) (hN : H.Normal) :
    SkewLeftBrace.Subbrace (BiSkew ψ) where
  carrier := {x : BiSkew ψ | x.val ∈ H}
  zero_mem' := H.one_mem
  add_mem' ha hb := H.mul_mem ha hb
  neg_mem' ha := H.inv_mem ha
  mul_mem' ha hb := circle_mul_mem_of_normal hN ha hb
  inv_mem' ha := circle_inv_mem_of_normal hN ha

@[simp, grind =]
theorem mem_subbraceDotOfNormal (H : Subgroup G) (hN : H.Normal) (x : BiSkew ψ) :
    x ∈ subbraceDotOfNormal ψ H hN ↔ x.val ∈ H := Iff.rfl

end BiSkewSubgroups

end Papers.arxiv_2501_17624
