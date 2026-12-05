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

public import Papers.arxiv_2501_17624.Section3
public import Papers.arxiv_2501_17624.Section4
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Yang--Baxter Solutions from Product Bracoids and Abelian Groups (`arXiv:2501.17624`, Section 5)

This module formalizes Section 5 of Alan Koch and Paul J. Truman, *Constructing skew bracoids via
abelian maps, and solutions to the Yang--Baxter equation* (`arXiv:2501.17624`):

- **Proposition `YBE2` & Theorem C(2)**: for groups $G_1, G_2$ and abelian maps
  $\alpha \in \mathrm{Ab}(G_1, G_2)$ and $\beta \in \mathrm{Ab}(G_2, G_1)$, the skew bracoid
  $(G_1 \times G_2, \circ, G_2, \cdot, \odot)$ contains the skew brace
  $K = \{1\} \times G_2 \le (G_1 \times G_2, \circ)$ (`prodBracoidContainsBrace`), yielding the
  right non-degenerate set-theoretic Yang--Baxter solution
  $$R((x_1, x_2), (y_1, y_2)) = (\lambda_{(x_1, x_2)}(y_1, y_2),\; \rho_{(y_1, y_2)}(x_1, x_2))$$
  where
  $$\lambda_{(x_1, x_2)}(y_1, y_2) = (1, \alpha(x_1^{-1}) y_2 \alpha(x_1)),$$
  $$\rho_{(y_1, y_2)}(x_1, x_2) = (\beta(y_2) x_1 \beta(x_2^{-1}) y_1 \beta(x_2 y_2^{-1}),\;
    \alpha(x_1)^{-1} y_2^{-1} \alpha(x_1) x_2 \alpha(x_1)^{-1} y_2 \alpha(x_1))$$
  (`ybe2Map`, `isRightNondegenerateYBESolution_ybe2Map`).
- **Left non-degeneracy characterization (Theorem C commentary)**: `ybe2Map α β` is left
  non-degenerate if and only if $G_1$ is trivial (`Subsingleton G₁`)
  (`isLeftNondegenerateYBESolution_ybe2Map_iff`).
- **Example 5.2 (representation specialization)**: explicit formula for $\alpha = \varrho : G \to
  \mathrm{GL}_n(F)$ and $\beta = 1$ (`repYbe2Map_apply`).
- **Example 5.3 ($C_8 \times S_4$)**: because $C_8$ is abelian, the factors $\beta(\tau)$,
  $\beta(\sigma^{-1})$, and $\beta(\sigma \tau^{-1})$ in $\rho_{(g^j, \tau)}(g^i, \sigma)_1$
  cancel identically to $g^{i+j}$ for all $\sigma, \tau \in S_4$ (`c8S4Ybe2Map_apply`); the
  piecewise formula in the source with $g^{i+j+4}$ for $\tau \notin A_4$ is documented in
  `README.md#formalization-notes` together with `c8S4_piecewise_counterexample` showing that the
  piecewise map does not satisfy the Yang--Baxter equation (nor agree with `ybe2Map`).
- **Concluding abelian-group construction**: for a commutative group $A$ and an idempotent
  endomorphism $\psi \in \mathrm{End}(A) = \mathrm{Ab}(A)$, $\phi(x) = x \psi(x^{-1})$ is also an
  idempotent abelian endomorphism, and both $R(x, y) = (\phi(y), \psi(y) x)$ and
  $R'(x, y) = (\psi(y), \phi(y) x)$ are right non-degenerate set-theoretic Yang--Baxter solutions
  (`commPhiAbelianMap`, `commYbeMap`, `commDualYbeMap`,
  `isRightNondegenerateYBESolution_commYbeMap`,
  `isRightNondegenerateYBESolution_commDualYbeMap`).

## Main declarations

- `Papers.arxiv_2501_17624.prodBracoidContainsBrace`, `Papers.arxiv_2501_17624.ybe2Left`,
  `Papers.arxiv_2501_17624.ybe2Right`, `Papers.arxiv_2501_17624.ybe2Map`,
  `Papers.arxiv_2501_17624.isRightNondegenerateYBESolution_ybe2Map`,
  `Papers.arxiv_2501_17624.isLeftNondegenerateYBESolution_ybe2Map_iff`: Proposition 5.1 and
  Theorem C(2).
- `Papers.arxiv_2501_17624.repYbe2Map_apply`: Example 5.2.
- `Papers.arxiv_2501_17624.c8S4Alpha`, `Papers.arxiv_2501_17624.c8S4Beta`,
  `Papers.arxiv_2501_17624.c8S4Ybe2Map_apply`,
  `Papers.arxiv_2501_17624.c8S4_piecewise_counterexample`: Example 5.3 ($C_8 \times S_4$; see
  `README.md#formalization-notes`).
- `Papers.arxiv_2501_17624.commPhiAbelianMap`, `Papers.arxiv_2501_17624.commYbeMap`,
  `Papers.arxiv_2501_17624.commDualYbeMap`,
  `Papers.arxiv_2501_17624.isRightNondegenerateYBESolution_commYbeMap`,
  `Papers.arxiv_2501_17624.isRightNondegenerateYBESolution_commDualYbeMap`: concluding abelian
  group solutions $R$ and $R'$.

## Source correspondence

- `Bracoids_and_Abelian_Maps.tex` Section 5 (Proposition 5.1, Examples 5.2 and 5.3, concluding
  abelian-group observation).
-/

@[expose] public section

namespace Papers.arxiv_2501_17624

open Group Group.AbelianMap Group.AbelianMap.BiSkew

section ProductYBE

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The subgroup $K = \{1\} \times G_2 \le (G_1 \times G_2, \circ)$: since
$(1, x_2) \circ (1, y_2) = (1, x_2 y_2)$, $\{1\} \times G_2$ is closed under $\circ$ and circle
inversion. -/
def sndCircleSubgroup (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    Subgroup (BiSkew (prodAbelianMap α β)) where
  carrier := {x | x.val.1 = 1}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.val.1 * β a.val.2⁻¹ * b.val.1 * β a.val.2 = 1
    rw [ha, hb, one_mul, mul_one, map_inv, inv_mul_cancel]
  inv_mem' {a} ha := by
    change β a.val.2 * a.val.1⁻¹ * β a.val.2⁻¹ = 1
    rw [ha, inv_one, mul_one, map_inv, mul_inv_cancel]

@[simp, grind =]
theorem mem_sndCircleSubgroup (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (x : BiSkew (prodAbelianMap α β)) :
    x ∈ sndCircleSubgroup α β ↔ x.val.1 = 1 := Iff.rfl

/-- On `prodBracoid α β`, the subgroup $K = \{1\} \times G_2 \le (G_1 \times G_2, \circ)$ acts
regularly on $G_2$ via $(1, g_2) \odot x_2 = g_2 x_2$, so `prodBracoid α β` contains a skew
brace. -/
def prodBracoidContainsBrace (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    let _ := prodBracoid α β
    SkewBracoid.ContainsBrace (BiSkew (prodAbelianMap α β)) (Additive G₂) :=
  let _ := prodBracoid α β
  { sub := sndCircleSubgroup α β
    bijective_orbit := by
      have horbit : ∀ k : sndCircleSubgroup α β,
          (k : BiSkew (prodAbelianMap α β)) • (0 : Additive G₂) =
            Additive.ofMul k.1.val.2 := by
        intro k
        apply Additive.toMul.injective
        change k.1.val.2 * α k.1.val.1⁻¹ * 1 * α k.1.val.1 = k.1.val.2
        rw [k.2, inv_one, map_one, mul_one, mul_one, mul_one]
      constructor
      · intro k₁ k₂ h
        dsimp only at h
        rw [horbit, horbit] at h
        have h2 : k₁.1.val.2 = k₂.1.val.2 := Additive.ofMul.injective h
        apply Subtype.ext
        apply BiSkew.ext
        exact Prod.ext (k₁.2.trans k₂.2.symm) h2
      · intro y
        refine ⟨⟨BiSkew.of (1, Additive.toMul y), rfl⟩, ?_⟩
        exact horbit ⟨BiSkew.of (1, Additive.toMul y), rfl⟩ }

/-- Left component $\lambda_{(x_1, x_2)}(y_1, y_2) = (1, \alpha(x_1^{-1}) y_2 \alpha(x_1))$ of the
product Yang--Baxter map. -/
def ybe2Left (α : AbelianMap G₁ G₂) (x y : G₁ × G₂) : G₁ × G₂ :=
  (1, α x.1⁻¹ * y.2 * α x.1)

/-- Right component
$\rho_{(y_1, y_2)}(x_1, x_2) = (\beta(y_2) x_1 \beta(x_2^{-1}) y_1 \beta(x_2 y_2^{-1}),\;
\alpha(x_1)^{-1} y_2^{-1} \alpha(x_1) x_2 \alpha(x_1)^{-1} y_2 \alpha(x_1))$ of the product
Yang--Baxter map. -/
def ybe2Right (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) (y x : G₁ × G₂) : G₁ × G₂ :=
  (β y.2 * x.1 * β x.2⁻¹ * y.1 * β (x.2 * y.2⁻¹),
   (α x.1)⁻¹ * y.2⁻¹ * α x.1 * x.2 * (α x.1)⁻¹ * y.2 * α x.1)

/-- The explicit Yang--Baxter map on $G_1 \times G_2$ induced by $\alpha \in \mathrm{Ab}(G_1, G_2)$
and $\beta \in \mathrm{Ab}(G_2, G_1)$. -/
def ybe2Map (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (p : (G₁ × G₂) × (G₁ × G₂)) : (G₁ × G₂) × (G₁ × G₂) :=
  (ybe2Left α p.1 p.2, ybe2Right α β p.2 p.1)

/-- Definitional equality for `ybe2Map`. -/
theorem ybe2Map_def (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    ybe2Map α β = fun p ↦ (ybe2Left α p.1 p.2, ybe2Right α β p.2 p.1) := rfl

@[simp, grind =]
theorem ybe2Map_apply (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) (x y : G₁ × G₂) :
    ybe2Map α β (x, y) = (ybe2Left α x y, ybe2Right α β y x) := rfl

/-- Exact identification of `ybe2Map α β` with the `ContainsBrace.ybeMap` of
`prodBracoidContainsBrace α β` transported via `BiSkew.equiv`. -/
theorem prodBracoidContainsBrace_ybeMap_eq (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁)
    (x y : BiSkew (prodAbelianMap α β)) :
    let _ := prodBracoid α β
    let p := (prodBracoidContainsBrace α β).ybeMap (x, y)
    (p.1.val, p.2.val) = ybe2Map α β (x.val, y.val) := by
  let _ := prodBracoid α β
  let C := prodBracoidContainsBrace α β
  have hsec : ∀ z : Additive G₂, C.sectionFun z = BiSkew.of (1, Additive.toMul z) := by
    intro z
    symm
    refine (C.eq_sectionFun_iff (k := BiSkew.of (1, Additive.toMul z)) rfl).mp ?_
    apply Additive.toMul.injective
    change Additive.toMul z * α 1⁻¹ * 1 * α 1 = Additive.toMul z
    simp only [inv_one, map_one, mul_one]
  have hlam : (C.lambdaFun x y).val = ybe2Left α x.val y.val := by
    rw [SkewBracoid.ContainsBrace.lambdaFun_apply, hsec]
    apply Prod.ext
    · rfl
    · change (x.val.2 * α x.val.1⁻¹ * 1 * α x.val.1)⁻¹ *
          (x.val.2 * α x.val.1⁻¹ * (y.val.2 * α y.val.1⁻¹ * 1 * α y.val.1) * α x.val.1) =
        α x.val.1⁻¹ * y.val.2 * α x.val.1
      rw [mul_one, mul_one, map_inv, map_inv]
      group
  have hrho : (C.rhoFun y x).val = ybe2Right α β y.val x.val := by
    have hlam_eq : C.lambdaFun x y = BiSkew.of (1, α x.val.1⁻¹ * y.val.2 * α x.val.1) :=
      BiSkew.ext hlam
    have hinv_snd : ∀ w : G₂,
        (prodAbelianMap α β).circleInv (1, w) = (1, w⁻¹) := by
      intro w
      rw [prodAbelianMap_circleInv]
      simp only [inv_one, map_one, one_mul, mul_one, map_inv, mul_inv_cancel]
    rw [SkewBracoid.ContainsBrace.rhoFun_apply, mul_assoc, hlam_eq]
    change (prodAbelianMap α β).circleMul
        ((prodAbelianMap α β).circleInv (1, α x.val.1⁻¹ * y.val.2 * α x.val.1))
        ((prodAbelianMap α β).circleMul x.val y.val) =
      ybe2Right α β y.val x.val
    rw [hinv_snd, prodAbelianMap_circleMul, prodAbelianMap_circleMul]
    have hβ_conj : β (α x.val.1⁻¹ * y.val.2 * α x.val.1) = β y.val.2 := by
      rw [map_mul, map_mul, β.comm (α x.val.1⁻¹) y.val.2, mul_assoc, ← map_mul β, ← map_mul α,
        inv_mul_cancel, map_one, map_one, mul_one]
    apply Prod.ext
    · change 1 * β ((α x.val.1⁻¹ * y.val.2 * α x.val.1)⁻¹)⁻¹ *
            (x.val.1 * β x.val.2⁻¹ * y.val.1 * β x.val.2) *
          β (α x.val.1⁻¹ * y.val.2 * α x.val.1)⁻¹ =
        β y.val.2 * x.val.1 * β x.val.2⁻¹ * y.val.1 * β (x.val.2 * y.val.2⁻¹)
      rw [inv_inv, one_mul, map_inv β (α x.val.1⁻¹ * y.val.2 * α x.val.1), hβ_conj, map_mul,
        map_inv, map_inv]
      group
    · change (α x.val.1⁻¹ * y.val.2 * α x.val.1)⁻¹ * α 1⁻¹ *
            (x.val.2 * α x.val.1⁻¹ * y.val.2 * α x.val.1) * α 1 =
        (α x.val.1)⁻¹ * y.val.2⁻¹ * α x.val.1 * x.val.2 * (α x.val.1)⁻¹ * y.val.2 * α x.val.1
      rw [inv_one, map_one, mul_one, mul_one, map_inv, mul_inv_rev, mul_inv_rev, inv_inv]
      group
  exact Prod.ext hlam hrho

/-- For any groups $G_1, G_2$ and abelian maps $\alpha \in \mathrm{Ab}(G_1, G_2)$,
$\beta \in \mathrm{Ab}(G_2, G_1)$, the map `ybe2Map α β` is a right non-degenerate set-theoretic
solution to the Yang--Baxter equation on $G_1 \times G_2$. -/
theorem isRightNondegenerateYBESolution_ybe2Map (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    YangBaxter.IsRightNondegenerateYBESolution (ybe2Map α β) := by
  let _ := prodBracoid α β
  let C := prodBracoidContainsBrace α β
  have hYBE := C.isRightNondegenerateYBESolution_ybeMap
  have hconj : ∀ a b : G₁ × G₂,
      ybe2Map α β (a, b) =
        ((C.ybeMap (BiSkew.of a, BiSkew.of b)).1.val,
         (C.ybeMap (BiSkew.of a, BiSkew.of b)).2.val) :=
    fun a b ↦ (prodBracoidContainsBrace_ybeMap_eq α β (BiSkew.of a) (BiSkew.of b)).symm
  rw [YangBaxter.isRightNondegenerateYBESolution_iff, YangBaxter.isYBESolution_iff_forall]
  constructor
  · intro x y z
    have h3 := (YangBaxter.isYBESolution_iff_forall C.ybeMap).mp hYBE.1
      (BiSkew.of x) (BiSkew.of y) (BiSkew.of z)
    have hval := congrArg (fun t : BiSkew (prodAbelianMap α β) ×
        BiSkew (prodAbelianMap α β) × BiSkew (prodAbelianMap α β) ↦
      (t.1.val, t.2.1.val, t.2.2.val)) h3
    simpa only [YangBaxter.map12_apply, YangBaxter.map23_apply, hconj, BiSkew.of_val] using hval
  · intro y
    have hbij := hYBE.2 (BiSkew.of y)
    have hfun : YangBaxter.ybeRight (ybe2Map α β) y =
        (BiSkew.equiv (prodAbelianMap α β)) ∘
          (YangBaxter.ybeRight C.ybeMap (BiSkew.of y)) ∘
          (BiSkew.equiv (prodAbelianMap α β)).symm := by
      ext x
      · exact congrArg Prod.fst (congrArg Prod.snd (hconj x y))
      · exact congrArg Prod.snd (congrArg Prod.snd (hconj x y))
    rw [hfun]
    exact (BiSkew.equiv _).bijective.comp (hbij.comp (BiSkew.equiv _).symm.bijective)

/-- `ybe2Map α β` is left non-degenerate if and only if $G_1$ is trivial (`Subsingleton G₁`). -/
theorem isLeftNondegenerateYBESolution_ybe2Map_iff (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) :
    YangBaxter.IsLeftNondegenerateYBESolution (ybe2Map α β) ↔ Subsingleton G₁ := by
  rw [YangBaxter.isLeftNondegenerateYBESolution_iff]
  constructor
  · rintro ⟨_, hbij⟩
    refine ⟨fun a b ↦ ?_⟩
    have hinj := (hbij (1, 1)).1
    have heq : YangBaxter.ybeLeft (ybe2Map α β) (1, 1) (a, 1) =
        YangBaxter.ybeLeft (ybe2Map α β) (1, 1) (b, 1) := rfl
    exact congrArg Prod.fst (hinj heq)
  · intro hsub
    refine ⟨(isRightNondegenerateYBESolution_ybe2Map α β).1, fun x ↦ ?_⟩
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ (1, α x.1 * y.2 * α x.1⁻¹), fun y ↦ ?_, fun y ↦ ?_⟩
    · apply Prod.ext
      · exact Subsingleton.elim _ _
      · change α x.1 * (α x.1⁻¹ * y.2 * α x.1) * α x.1⁻¹ = y.2
        rw [map_inv]
        group
    · apply Prod.ext
      · exact Subsingleton.elim _ _
      · change α x.1⁻¹ * (α x.1 * y.2 * α x.1⁻¹) * α x.1 = y.2
        rw [map_inv]
        group

end ProductYBE

section Section5Examples

/-- Specializing `ybe2Map` to $\alpha = \varrho : G \to \mathrm{GL}_n(F)$ and $\beta = 1$ yields
$$R((g, A), (h, B)) = ((1, \varrho(g^{-1}) B \varrho(g)),\;
  (g h, \varrho(g)^{-1} B^{-1} \varrho(g) A \varrho(g^{-1}) B \varrho(g))).$$ -/
theorem repYbe2Map_apply {G F : Type*} [CommGroup G] [CommRing F] {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n F)
    (g h : G) (A B : Matrix.GeneralLinearGroup n F) :
    ybe2Map (repAbelianMap ρ) (AbelianMap.triv (Matrix.GeneralLinearGroup n F) G)
        ((g, A), (h, B)) =
      ((1, ρ g⁻¹ * B * ρ g), (g * h, (ρ g)⁻¹ * B⁻¹ * ρ g * A * ρ g⁻¹ * B * ρ g)) := by
  simp only [ybe2Map_apply, ybe2Left, ybe2Right, repAbelianMap_apply,
    AbelianMap.triv_apply, inv_one, one_mul, mul_one, map_inv]

/-- When the first factor $G_1$ is abelian, every $\beta$-factor in `ybe2Right` cancels, so
$\rho_{(y_1, y_2)}(x_1, x_2)_1 = x_1 y_1$ independently of $\beta$. -/
theorem ybe2Right_fst_of_comm {G₁ G₂ : Type*} [CommGroup G₁] [Group G₂]
    (α : AbelianMap G₁ G₂) (β : AbelianMap G₂ G₁) (x y : G₁ × G₂) :
    (ybe2Right α β y x).1 = x.1 * y.1 := by
  change β y.2 * x.1 * β x.2⁻¹ * y.1 * β (x.2 * y.2⁻¹) = x.1 * y.1
  have h1 : β y.2 * x.1 * β x.2⁻¹ * y.1 * β (x.2 * y.2⁻¹) =
      (β y.2 * β x.2⁻¹ * β (x.2 * y.2⁻¹)) * (x.1 * y.1) := by ac_rfl
  rw [h1, ← map_mul, ← map_mul]
  have h2 : y.2 * x.2⁻¹ * (x.2 * y.2⁻¹) = 1 := by group
  rw [h2, map_one, one_mul]

/-- The $4$-cycle $\pi = (0\,1\,2\,3) \in S_4$. -/
def c8S4Pi : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The $4$-cycle `c8S4Pi` has order dividing $4$. -/
theorem c8S4Pi_pow_four : c8S4Pi ^ 4 = 1 := by decide

/-- The abelian map $\alpha \in \mathrm{Ab}(C_8, S_4)$ sending $g^i \mapsto \pi^i$. -/
def c8S4Alpha : AbelianMap (Multiplicative (ZMod 8)) (Equiv.Perm (Fin 4)) :=
  AbelianMap.ofDomainCommGroup
    { toFun := fun x ↦ c8S4Pi ^ (Multiplicative.toAdd x).val
      map_one' := by
        change c8S4Pi ^ ((0 : ZMod 8).val) = 1
        rfl
      map_mul' := fun x y ↦ by
        change c8S4Pi ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          c8S4Pi ^ (Multiplicative.toAdd x).val * c8S4Pi ^ (Multiplicative.toAdd y).val
        rw [← pow_add]
        have hmod : ∀ a b : ZMod 8, (a + b).val % 4 = (a.val + b.val) % 4 := by decide
        have hpow : ∀ k : ℕ, c8S4Pi ^ k = c8S4Pi ^ (k % 4) := by
          intro k
          conv_lhs => rw [← Nat.div_add_mod k 4]
          rw [pow_add, pow_mul, c8S4Pi_pow_four, one_pow, one_mul]
        rw [hpow (Multiplicative.toAdd x + Multiplicative.toAdd y).val,
          hpow ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val),
          hmod] }

/-- The abelian map $\beta \in \mathrm{Ab}(S_4, C_8)$ sending $\sigma \in A_4$ to $1$ and
$\sigma \notin A_4$ to $g^4$. -/
def c8S4Beta : AbelianMap (Equiv.Perm (Fin 4)) (Multiplicative (ZMod 8)) :=
  AbelianMap.ofCommGroup
    { toFun := fun σ ↦
        if Equiv.Perm.sign σ = 1 then 1 else Multiplicative.ofAdd (4 : ZMod 8)
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        rw [map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2 <;>
        · rw [h1, h2]; decide }

/-- Because $C_8$ is abelian, the $\beta$-factors in `ybe2Map c8S4Alpha c8S4Beta` cancel for every
$\sigma, \tau \in S_4$, so `ybe2Map` evaluates uniformly to
$R((g^i, \sigma), (g^j, \tau)) = ((1, \pi^{-i} \tau \pi^i),\;
(g^{i+j}, \pi^{-i} \tau^{-1} \pi^i \sigma \pi^{-i} \tau \pi^i))$. -/
theorem c8S4Ybe2Map_apply (i j : ZMod 8) (σ τ : Equiv.Perm (Fin 4)) :
    ybe2Map c8S4Alpha c8S4Beta
        ((Multiplicative.ofAdd i, σ), (Multiplicative.ofAdd j, τ)) =
      let a := c8S4Alpha (Multiplicative.ofAdd i)
      ((1, a⁻¹ * τ * a),
       (Multiplicative.ofAdd (i + j), a⁻¹ * τ⁻¹ * a * σ * a⁻¹ * τ * a)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change c8S4Alpha (Multiplicative.ofAdd i)⁻¹ * τ * c8S4Alpha (Multiplicative.ofAdd i) = _
      rw [map_inv]
  · apply Prod.ext
    · exact ybe2Right_fst_of_comm c8S4Alpha c8S4Beta
        (Multiplicative.ofAdd i, σ) (Multiplicative.ofAdd j, τ)
    · rfl

/-- Counterexample on $C_8 \times S_4$: the piecewise map shifting the $C_8$-exponent by $4$ when
$\tau \notin A_4$ does not agree with `ybe2Map c8S4Alpha c8S4Beta` and fails the Yang--Baxter
equation (witnessed at $x = (1, 1)$, $y = (1, (0\,1))$, $z = (1, (0\,1))$). -/
theorem c8S4_piecewise_counterexample :
    let R_paper : (Multiplicative (ZMod 8) × Equiv.Perm (Fin 4)) ×
        (Multiplicative (ZMod 8) × Equiv.Perm (Fin 4)) →
        (Multiplicative (ZMod 8) × Equiv.Perm (Fin 4)) ×
        (Multiplicative (ZMod 8) × Equiv.Perm (Fin 4)) :=
      fun p ↦
        let i := Multiplicative.toAdd p.1.1
        let j := Multiplicative.toAdd p.2.1
        let σ := p.1.2
        let τ := p.2.2
        let a := c8S4Alpha p.1.1
        let p2 := a⁻¹ * τ⁻¹ * a * σ * a⁻¹ * τ * a
        if Equiv.Perm.sign τ = 1 then
          ((1, a⁻¹ * τ * a), (Multiplicative.ofAdd (i + j), p2))
        else
          ((1, a⁻¹ * τ * a), (Multiplicative.ofAdd (i + j + 4), p2))
    R_paper ≠ ybe2Map c8S4Alpha c8S4Beta ∧ ¬ YangBaxter.IsYBESolution R_paper := by
  intro R_paper
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have ht_sign : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)
  have ht_ne : Equiv.Perm.sign t ≠ 1 := by rw [ht_sign]; decide
  constructor
  · intro heq
    have h1 := congrArg (fun f ↦ (f ((1, 1), (1, t))).2.1) heq
    have hL : (R_paper ((1, 1), (1, t))).2.1 = Multiplicative.ofAdd (4 : ZMod 8) := by
      simp [R_paper, ht_ne]
    have hR : (ybe2Map c8S4Alpha c8S4Beta ((1, 1), (1, t))).2.1 = 1 := by
      have h := congrArg (fun p ↦ p.2.1) (c8S4Ybe2Map_apply 0 0 1 t)
      simpa only [add_zero, ofAdd_zero] using h
    rw [hL, hR] at h1
    revert h1
    decide
  · intro hYBE
    have h3 := (YangBaxter.isYBESolution_iff_forall R_paper).mp hYBE (1, 1) (1, t) (1, t)
    have h2 : (YangBaxter.map12 R_paper (YangBaxter.map23 R_paper
          (YangBaxter.map12 R_paper ((1, 1), (1, t), (1, t))))).2.1.1 =
        (YangBaxter.map23 R_paper (YangBaxter.map12 R_paper
          (YangBaxter.map23 R_paper ((1, 1), (1, t), (1, t))))).2.1.1 :=
      congrArg (fun q ↦ q.2.1.1) h3
    have ha1 : c8S4Alpha (1 : Multiplicative (ZMod 8)) = 1 := map_one _
    have h44 : (4 : ZMod 8) + 4 = 0 := by decide
    have hmul_t : t * t = 1 := Equiv.swap_mul_self 0 1
    have hinv_t : t⁻¹ = t := inv_eq_of_mul_eq_one_right hmul_t
    have hR_1t : R_paper ((1, 1), (1, t)) = ((1, t), (Multiplicative.ofAdd (4 : ZMod 8), 1)) := by
      simp [R_paper, ht_ne, ha1, hinv_t, hmul_t]
    have hR_tt : R_paper ((1, t), (1, t)) = ((1, t), (Multiplicative.ofAdd (4 : ZMod 8), t)) := by
      simp [R_paper, ht_ne, ha1, hinv_t, hmul_t]
    have hR_4t : R_paper ((Multiplicative.ofAdd (4 : ZMod 8), 1), (1, t)) =
        ((1, t), (1, 1)) := by
      have ha4 : c8S4Alpha (Multiplicative.ofAdd (4 : ZMod 8)) = 1 := by
        change c8S4Pi ^ (4 : ZMod 8).val = 1
        exact c8S4Pi_pow_four
      simp only [R_paper, ht_ne, ↓reduceIte, ha4, inv_one, one_mul, mul_one,
        toAdd_ofAdd, toAdd_one, add_zero, h44, hinv_t, hmul_t]
      rfl
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, hR_1t, hR_4t, hR_tt] at h2
    revert h2
    decide

end Section5Examples

section CommGroupYBE

variable {A : Type*} [CommGroup A]

/-- For a commutative group $A$ and an endomorphism $\psi \in \mathrm{End}(A) = \mathrm{Ab}(A)$,
the map $\phi(x) = x \psi(x^{-1})$ is itself an abelian endomorphism of $A$. -/
def commPhiAbelianMap (ψ : AbelianMap A A) : AbelianMap A A where
  toFun x := ψ.phi x
  map_one' := ψ.phi_one
  map_mul' x y := by
    simp only [AbelianMap.phi_apply, mul_inv_rev, map_mul]
    ac_rfl
  comm' x y := mul_comm _ _

@[simp, grind =]
theorem commPhiAbelianMap_apply (ψ : AbelianMap A A) (x : A) :
    commPhiAbelianMap ψ x = ψ.phi x := rfl

/-- On a commutative group $A$, the dual relation $\psi(x) = x \phi(x^{-1})$ holds, i.e., the
$\phi$-map of `commPhiAbelianMap ψ` is $\psi$ itself. -/
theorem commPhiAbelianMap_phi (ψ : AbelianMap A A) (x : A) :
    (commPhiAbelianMap ψ).phi x = ψ x := by
  change x * (x⁻¹ * ψ (x⁻¹)⁻¹) = ψ x
  rw [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

/-- If $\psi \in \mathrm{End}(A)$ is idempotent on a commutative group $A$, then
`commPhiAbelianMap ψ` is also idempotent. -/
theorem commPhiAbelianMap_idempotent (ψ : AbelianMap A A) (hidem : ∀ x : A, ψ (ψ x) = ψ x)
    (x : A) :
    commPhiAbelianMap ψ (commPhiAbelianMap ψ x) = commPhiAbelianMap ψ x :=
  ψ.phi_phi_of_idempotent hidem x

/-- The simplified Yang--Baxter map $R(x, y) = (\phi(y), \psi(y) x)$ on a commutative group $A$
for an idempotent endomorphism $\psi \in \mathrm{End}(A)$. -/
def commYbeMap (ψ : AbelianMap A A) (p : A × A) : A × A :=
  (ψ.phi p.2, ψ p.2 * p.1)

/-- Definitional equality for `commYbeMap`. -/
theorem commYbeMap_def (ψ : AbelianMap A A) :
    commYbeMap ψ = fun p ↦ (ψ.phi p.2, ψ p.2 * p.1) := rfl

@[simp, grind =]
theorem commYbeMap_apply (ψ : AbelianMap A A) (x y : A) :
    commYbeMap ψ (x, y) = (ψ.phi y, ψ y * x) := rfl

/-- The dual Yang--Baxter map $R'(x, y) = (\psi(y), \phi(y) x)$ on a commutative group $A$
associated to `commPhiAbelianMap ψ`. -/
def commDualYbeMap (ψ : AbelianMap A A) (p : A × A) : A × A :=
  (ψ p.2, ψ.phi p.2 * p.1)

/-- Definitional equality for `commDualYbeMap`. -/
theorem commDualYbeMap_def (ψ : AbelianMap A A) :
    commDualYbeMap ψ = fun p ↦ (ψ p.2, ψ.phi p.2 * p.1) := rfl

@[simp, grind =]
theorem commDualYbeMap_apply (ψ : AbelianMap A A) (x y : A) :
    commDualYbeMap ψ (x, y) = (ψ y, ψ.phi y * x) := rfl

/-- On a commutative group $A$, `ybe1Map ψ` simplifies to $R(x, y) = (\phi(y), \psi(y) x)$. -/
theorem ybe1Map_eq_commYbeMap (ψ : AbelianMap A A) :
    ybe1Map ψ = commYbeMap ψ := by
  ext ⟨x, y⟩
  · change ψ x * ψ.phi y * ψ x⁻¹ = ψ.phi y
    rw [mul_comm (ψ x) (ψ.phi y), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · change ψ x * (ψ.phi y)⁻¹ * ψ x⁻¹ * x * y = ψ y * x
    rw [ψ.phi_apply, map_inv, map_inv, mul_inv_rev, inv_inv]
    have h1 : ψ x * (ψ y * y⁻¹) * (ψ x)⁻¹ * x * y =
        (ψ x * (ψ x)⁻¹) * (y⁻¹ * y) * (ψ y * x) := by ac_rfl
    rw [h1, mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]

/-- For any commutative group $A$ and idempotent $\psi \in \mathrm{End}(A)$,
$R(x, y) = (\phi(y), \psi(y) x)$ is a right non-degenerate solution to the Yang--Baxter equation.
-/
theorem isRightNondegenerateYBESolution_commYbeMap (ψ : AbelianMap A A)
    (hidem : ∀ x : A, ψ (ψ x) = ψ x) :
    YangBaxter.IsRightNondegenerateYBESolution (commYbeMap ψ) := by
  rw [← ybe1Map_eq_commYbeMap ψ]
  exact isRightNondegenerateYBESolution_ybe1Map ψ hidem

/-- For any commutative group $A$ and idempotent $\psi \in \mathrm{End}(A)$,
$R'(x, y) = (\psi(y), \phi(y) x)$ is also a right non-degenerate solution to the Yang--Baxter
equation. -/
theorem isRightNondegenerateYBESolution_commDualYbeMap (ψ : AbelianMap A A)
    (hidem : ∀ x : A, ψ (ψ x) = ψ x) :
    YangBaxter.IsRightNondegenerateYBESolution (commDualYbeMap ψ) := by
  have heq : commDualYbeMap ψ = commYbeMap (commPhiAbelianMap ψ) := by
    ext ⟨x, y⟩
    · exact (commPhiAbelianMap_phi ψ y).symm
    · rfl
  rw [heq]
  exact isRightNondegenerateYBESolution_commYbeMap (commPhiAbelianMap ψ)
    (commPhiAbelianMap_idempotent ψ hidem)

end CommGroupYBE

end Papers.arxiv_2501_17624
