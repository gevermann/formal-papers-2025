module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2512_24546.Presentation
public import Papers.arxiv_2512_24546.GroupZeta

/-!
# Subgroup Stratification of Semidirect Products and 1-Cocycle Decomposition

Formalization of Yuto Nogata, *"Non-isomorphic metacyclic $p$-groups of split type with the same
group zeta function"*, `arXiv:2512.24546` (CC BY 4.0), Section 3 (equations (3.1)–(3.3),
Fact 3.1, and Corollary 3.2).

## Main definitions and results

* `semidirectSubgroupStratum`: the fiber $S_{W,L}(G) = \{ H \le G \mid H \cap V = W,\ \pi(H) = L \}$
  for a semidirect product $G = V \rtimes_\phi U$.
* `SemidirectCrossedHom`: 1-cocycles $Z^1(L, V)$ for the restricted action of $L \le U$ on $V$.
* `semidirectBotStratumEquivCrossedHom`: the bijection
  $S_{\{1\}, L}(V \rtimes_\phi U) \simeq Z^1(L, V)$.
* `semidirectSubgroupStratumEquivQuotient`: the quotient reduction
  $S_{W, L}(V \rtimes_\phi U) \simeq S_{\{1\}, L}((V/W) \rtimes_{\bar{\phi}} L)$ when
  $W \trianglelefteq V$ is $L$-invariant.
* `subgpA`, `subgpB`, `kernelMultiplier`, `kernelNormSum`, `kernelNormHom`: the canonical
  subgroups $A_i \le H$, $B_j \le K$, and norm endomorphisms $N_{i,j} \in \mathrm{End}(M_i)$ for
  $M(p^m, p^n, u)$.
* `crossedHomEquivKernelNij`: **Fact 3.1** (`fac:Z1-kernel-Nij`), establishing the bijection
  $Z^1(B_j, H/A_i) \simeq \ker(N_{i,j})$.
* `subgroupOrderCount_primePow_eq_sum_kernel`: **Corollary 3.2** (`cor:aptG-KerNij-eq`),
  expressing $a_{p^t}(M(p^m, p^n, u))$ as $\sum_{i=\max\{0,t-n\}}^{\min\{t,m\}} |\ker(N_{i,t-i})|$.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

open scoped BigOperators

/-! ### 1. General Semidirect Product Subgroup Stratification and 1-Cocycles -/

/-- For a semidirect product $G = V \rtimes_\phi U$ with canonical inclusion
$\mathrm{inl} : V \to* G$ and projection $\pi = \mathrm{rightHom} : G \to* U$, the stratum
$S_{W,L}(G)$ consists of all subgroups $H \le G$ satisfying $H \cap V = W$ and $\pi(H) = L$
(`arXiv:2512.24546`, Section 3). -/
def semidirectSubgroupStratum {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    (W : Subgroup V) (L : Subgroup U) : Set (Subgroup (V ⋊[φ] U)) :=
  { H | H.comap SemidirectProduct.inl = W ∧ H.map SemidirectProduct.rightHom = L }

@[simp]
theorem mem_semidirectSubgroupStratum_iff {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {W : Subgroup V} {L : Subgroup U} {H : Subgroup (V ⋊[φ] U)} :
    H ∈ semidirectSubgroupStratum (φ := φ) W L ↔
      H.comap SemidirectProduct.inl = W ∧ H.map SemidirectProduct.rightHom = L :=
  Iff.rfl

/-- Every subgroup $H \le V \rtimes_\phi U$ belongs to the unique stratum indexed by
$(H \cap V, \pi(H))$. -/
theorem mem_semidirectSubgroupStratum_self {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    (H : Subgroup (V ⋊[φ] U)) :
    H ∈ semidirectSubgroupStratum (φ := φ)
      (H.comap SemidirectProduct.inl) (H.map SemidirectProduct.rightHom) :=
  ⟨rfl, rfl⟩

/-- Distinct pairs $(W, L)$ determine disjoint subgroup strata. -/
theorem semidirectSubgroupStratum_disjoint {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {W₁ W₂ : Subgroup V} {L₁ L₂ : Subgroup U} (hne : (W₁, L₁) ≠ (W₂, L₂)) :
    Disjoint (semidirectSubgroupStratum (φ := φ) W₁ L₁)
      (semidirectSubgroupStratum (φ := φ) W₂ L₂) := by
  rw [Set.disjoint_left]
  rintro H ⟨hW₁, hL₁⟩ ⟨hW₂, hL₂⟩
  exact hne (Prod.ext (hW₁.symm.trans hW₂) (hL₁.symm.trans hL₂))

/-- Normality criterion (`arXiv:2512.24546`, Section 3): for $W \le V$ and $L \le U$,
$W \trianglelefteq \pi^{-1}(L)$ if and only if $W \trianglelefteq V$ and $\phi(\ell)(W) = W$
for every $\ell \in L$. -/
theorem inl_subgroupOf_comap_rightHom_normal_iff {V U : Type*} [Group V] [Group U]
    {φ : U →* MulAut V} (W : Subgroup V) (L : Subgroup U) :
    ((W.map (SemidirectProduct.inl (φ := φ))).subgroupOf
      (L.comap (SemidirectProduct.rightHom (φ := φ)))).Normal ↔
      W.Normal ∧ ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W := by
  let P := L.comap (SemidirectProduct.rightHom (φ := φ))
  let W' := (W.map (SemidirectProduct.inl (φ := φ))).subgroupOf P
  have hmem_W' : ∀ g : P, g ∈ W' ↔ g.1.left ∈ W ∧ g.1.right = 1 := by
    intro g
    simp only [W', Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨w, hw, hweq⟩
      exact ⟨by rw [← hweq]; exact hw, by rw [← hweq]; rfl⟩
    · rintro ⟨hleft, hright⟩
      refine ⟨g.1.left, hleft, ?_⟩
      ext <;> simp [hright]
  constructor
  · intro hN
    refine ⟨⟨fun w hw v ↦ ?_⟩, fun ℓ hℓ ↦ ?_⟩
    · have hw' : (⟨SemidirectProduct.inl w, L.one_mem⟩ : P) ∈ W' :=
        (hmem_W' _).mpr ⟨hw, rfl⟩
      have hconj := hN.conj_mem _ hw' ⟨SemidirectProduct.inl v, L.one_mem⟩
      have hleft := ((hmem_W' _).mp hconj).1
      simpa using hleft
    · ext w
      simp only [Subgroup.mem_map, MonoidHom.coe_ofClass]
      constructor
      · rintro ⟨w₀, hw₀, rfl⟩
        have hw' : (⟨SemidirectProduct.inl w₀, L.one_mem⟩ : P) ∈ W' :=
          (hmem_W' _).mpr ⟨hw₀, rfl⟩
        have hconj := hN.conj_mem _ hw' ⟨⟨1, ℓ⟩, hℓ⟩
        have hleft := ((hmem_W' _).mp hconj).1
        simpa using hleft
      · intro hw
        refine ⟨(φ ℓ⁻¹) w, ?_, by simp⟩
        have hw' : (⟨SemidirectProduct.inl w, L.one_mem⟩ : P) ∈ W' :=
          (hmem_W' _).mpr ⟨hw, rfl⟩
        have hconj := hN.conj_mem _ hw' ⟨⟨1, ℓ⁻¹⟩, L.inv_mem hℓ⟩
        have hleft := ((hmem_W' _).mp hconj).1
        simpa using hleft
  · rintro ⟨hW, hinv⟩
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨hnW, hnr⟩ := (hmem_W' n).mp hn
    have hgr : g.1.right ∈ L := g.2
    rw [hmem_W']
    refine ⟨?_, by simp [hnr]⟩
    have h1 : (g * n * g⁻¹).1.left = g.1.left * (φ g.1.right n.1.left) * g.1.left⁻¹ := by
      simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hnr]
    rw [h1]
    have hφn : φ g.1.right n.1.left ∈ W := by
      have heq := hinv g.1.right hgr
      rw [← heq, Subgroup.mem_map]
      exact ⟨n.1.left, hnW, rfl⟩
    exact hW.conj_mem _ hφn g.1.left

/-- A 1-cocycle (crossed homomorphism) $f \in Z^1(L, V)$ for the action of $L \le U$ on $V$ via
$\phi : U \to* \mathrm{MulAut}(V)$, satisfying $f(xy) = f(x)\,\phi(x)(f(y))$. -/
structure SemidirectCrossedHom {V U : Type*} [Group V] [Group U] (φ : U →* MulAut V)
    (L : Subgroup U) where
  /-- Underlying map $L \to V$. -/
  toFun : L → V
  /-- The 1-cocycle identity $f(xy) = f(x)\,\phi(x)(f(y))$. -/
  map_mul' : ∀ x y : L, toFun (x * y) = toFun x * φ x (toFun y)

instance {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V} {L : Subgroup U} :
    CoeFun (SemidirectCrossedHom φ L) (fun _ ↦ L → V) where
  coe := SemidirectCrossedHom.toFun

@[ext]
theorem SemidirectCrossedHom.ext {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} {f g : SemidirectCrossedHom φ L} (h : ∀ x : L, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

@[simp]
theorem SemidirectCrossedHom.map_mul {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (f : SemidirectCrossedHom φ L) (x y : L) :
    f (x * y) = f x * φ x (f y) :=
  f.map_mul' x y

@[simp]
theorem SemidirectCrossedHom.map_one {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (f : SemidirectCrossedHom φ L) : f 1 = 1 := by
  have h := f.map_mul 1 1
  simp only [mul_one, OneMemClass.coe_one, _root_.map_one, MulAut.one_apply] at h
  calc f 1 = f 1 * (f 1 * (f 1)⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = (f 1 * f 1) * (f 1)⁻¹ := (mul_assoc _ _ _).symm
    _ = f 1 * (f 1)⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel _

theorem SemidirectCrossedHom.map_inv {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (f : SemidirectCrossedHom φ L) (x : L) :
    f x⁻¹ = φ x⁻¹ (f x)⁻¹ := by
  have h := f.map_mul x⁻¹ x
  rw [inv_mul_cancel, f.map_one] at h
  rw [_root_.map_inv]
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The graph subgroup $\{ (f(\ell), \ell) \mid \ell \in L \} \le V \rtimes_\phi U$ associated to a
1-cocycle $f \in Z^1(L, V)$. -/
def SemidirectCrossedHom.toSubgroup {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (f : SemidirectCrossedHom φ L) : Subgroup (V ⋊[φ] U) where
  carrier := { g | ∃ x : L, g = ⟨f x, x.1⟩ }
  one_mem' := ⟨1, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x * y, ?_⟩
    ext <;> simp
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨x⁻¹, ?_⟩
    ext <;> simp [SemidirectCrossedHom.map_inv]

theorem SemidirectCrossedHom.toSubgroup_mem_stratum {V U : Type*} [Group V] [Group U]
    {φ : U →* MulAut V} {L : Subgroup U} (f : SemidirectCrossedHom φ L) :
    f.toSubgroup ∈ semidirectSubgroupStratum (φ := φ) ⊥ L := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Subgroup.mem_comap, SemidirectCrossedHom.toSubgroup, Subgroup.mem_mk,
      Subgroup.mem_bot]
    constructor
    · rintro ⟨x, hx⟩
      have hx1 : (1 : U) = x.1 := congrArg SemidirectProduct.right hx
      have hx_eq : x = 1 := Subtype.ext hx1.symm
      have hv : v = f x := congrArg SemidirectProduct.left hx
      rw [hv, hx_eq, f.map_one]
    · rintro rfl
      exact ⟨1, by ext <;> simp⟩
  · ext u
    simp only [Subgroup.mem_map, SemidirectCrossedHom.toSubgroup, Subgroup.mem_mk,
      SemidirectProduct.rightHom_eq_right]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact x.2
    · intro hu
      exact ⟨⟨f ⟨u, hu⟩, u⟩, ⟨⟨u, hu⟩, rfl⟩, rfl⟩

/-- Chosen lift in $H \in S_{\{1\}, L}(V \rtimes_\phi U)$ of an element $x \in L$. -/
noncomputable def sectionLift {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (H : semidirectSubgroupStratum (φ := φ) ⊥ L) (x : L) : V ⋊[φ] U :=
  Classical.choose (show ∃ h ∈ H.1, h.right = x.1 by
    have hx : x.1 ∈ H.1.map SemidirectProduct.rightHom := H.2.2.symm ▸ x.2
    simpa [Subgroup.mem_map] using hx)

theorem sectionLift_mem {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (H : semidirectSubgroupStratum (φ := φ) ⊥ L) (x : L) :
    sectionLift H x ∈ H.1 :=
  (Classical.choose_spec (show ∃ h ∈ H.1, h.right = x.1 by
    have hx : x.1 ∈ H.1.map SemidirectProduct.rightHom := H.2.2.symm ▸ x.2
    simpa [Subgroup.mem_map] using hx)).1

theorem sectionLift_right {V U : Type*} [Group V] [Group U] {φ : U →* MulAut V}
    {L : Subgroup U} (H : semidirectSubgroupStratum (φ := φ) ⊥ L) (x : L) :
    (sectionLift H x).right = x.1 :=
  (Classical.choose_spec (show ∃ h ∈ H.1, h.right = x.1 by
    have hx : x.1 ∈ H.1.map SemidirectProduct.rightHom := H.2.2.symm ▸ x.2
    simpa [Subgroup.mem_map] using hx)).2

/-- **1-Cocycle bijection** (`arXiv:2512.24546`, Section 3, equation (3.1) for $W = \{1\}$):
there is a canonical bijection $S_{\{1\}, L}(V \rtimes_\phi U) \simeq Z^1(L, V)$. -/
noncomputable def semidirectBotStratumEquivCrossedHom {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (L : Subgroup U) :
    semidirectSubgroupStratum (φ := φ) ⊥ L ≃ SemidirectCrossedHom φ L where
  toFun H :=
    { toFun := fun x ↦ (sectionLift H x).left
      map_mul' := fun x y ↦ by
        have hxy_mem := sectionLift_mem H (x * y)
        have hxy_r := sectionLift_right H (x * y)
        have hx_mem := sectionLift_mem H x
        have hx_r := sectionLift_right H x
        have hy_mem := sectionLift_mem H y
        have hy_r := sectionLift_right H y
        have hprod_mem : sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹ ∈ H.1 :=
          H.1.mul_mem hxy_mem (H.1.inv_mem (H.1.mul_mem hx_mem hy_mem))
        have hprod_r :
            (sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹).right = 1 := by
          simp [hxy_r, hx_r, hy_r]
        have hinl_mem : (sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹).left ∈
            H.1.comap SemidirectProduct.inl := by
          rw [Subgroup.mem_comap]
          have heq : SemidirectProduct.inl
              (sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹).left =
              sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹ := by
            ext
            · simp
            · simpa using hprod_r.symm
          rwa [heq]
        rw [H.2.1, Subgroup.mem_bot] at hinl_mem
        have hleft_eq :
            (sectionLift H (x * y)).left = (sectionLift H x * sectionLift H y).left := by
          have h1 : (sectionLift H (x * y) * (sectionLift H x * sectionLift H y)⁻¹).left = 1 :=
            hinl_mem
          rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
            SemidirectProduct.mul_right, hx_r, hy_r, hxy_r, ← Subgroup.coe_mul,
            ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
          exact mul_inv_eq_one.mp h1
        simpa [SemidirectProduct.mul_left, hx_r] using hleft_eq }
  invFun f := ⟨f.toSubgroup, f.toSubgroup_mem_stratum⟩
  left_inv H := by
    apply Subtype.ext
    ext g
    change (∃ x : L, g = ⟨(sectionLift H x).left, x.1⟩) ↔ g ∈ H.1
    constructor
    · rintro ⟨x, rfl⟩
      have heq : (⟨(sectionLift H x).left, x.1⟩ : V ⋊[φ] U) = sectionLift H x := by
        ext <;> simp [sectionLift_right]
      rw [heq]
      exact sectionLift_mem H x
    · intro hg
      have hgr : g.right ∈ L := H.2.2 ▸ Subgroup.mem_map_of_mem SemidirectProduct.rightHom hg
      refine ⟨⟨g.right, hgr⟩, ?_⟩
      ext
      · dsimp only
        have hh_mem := sectionLift_mem H ⟨g.right, hgr⟩
        have hh_r := sectionLift_right H ⟨g.right, hgr⟩
        have hdiff_mem : g * (sectionLift H ⟨g.right, hgr⟩)⁻¹ ∈ H.1 :=
          H.1.mul_mem hg (H.1.inv_mem hh_mem)
        have hdiff_r : (g * (sectionLift H ⟨g.right, hgr⟩)⁻¹).right = 1 := by simp [hh_r]
        have hinl_mem : (g * (sectionLift H ⟨g.right, hgr⟩)⁻¹).left ∈
            H.1.comap SemidirectProduct.inl := by
          rw [Subgroup.mem_comap]
          have heq : SemidirectProduct.inl (g * (sectionLift H ⟨g.right, hgr⟩)⁻¹).left =
              g * (sectionLift H ⟨g.right, hgr⟩)⁻¹ := by
            ext <;> simp [hdiff_r]
          rwa [heq]
        rw [H.2.1, Subgroup.mem_bot] at hinl_mem
        rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hh_r,
          ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hinl_mem
        exact mul_inv_eq_one.mp hinl_mem
      · rfl
  right_inv f := by
    ext x
    dsimp only
    have hmem : ∃ y : L, sectionLift ⟨f.toSubgroup, f.toSubgroup_mem_stratum⟩ x = ⟨f y, y.1⟩ :=
      sectionLift_mem ⟨f.toSubgroup, f.toSubgroup_mem_stratum⟩ x
    obtain ⟨y, hy⟩ := hmem
    have hyx : y = x := Subtype.ext (by
      have := sectionLift_right ⟨f.toSubgroup, f.toSubgroup_mem_stratum⟩ x
      rw [hy] at this
      exact this)
    rw [hy, hyx]

/-- Induced action of $L \le U$ on $V / W$ when $W \trianglelefteq V$ is $L$-invariant. -/
def quotientAction {V U : Type*} [Group V] [Group U] (φ : U →* MulAut V)
    {W : Subgroup V} {L : Subgroup U} (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W) :
    L →* MulAut (V ⧸ W) where
  toFun ℓ :=
    { toFun := QuotientGroup.map W W (φ ℓ : V →* V)
        (Subgroup.map_le_iff_le_comap.mp (hW_inv ℓ.1 ℓ.2).le)
      invFun := QuotientGroup.map W W (φ ℓ⁻¹ : V →* V)
        (Subgroup.map_le_iff_le_comap.mp (hW_inv ℓ.1⁻¹ (L.inv_mem ℓ.2)).le)
      left_inv := fun q ↦ QuotientGroup.induction_on q fun v ↦ by
        simp [QuotientGroup.map_mk]
      right_inv := fun q ↦ QuotientGroup.induction_on q fun v ↦ by
        simp [QuotientGroup.map_mk]
      map_mul' := fun q₁ q₂ ↦ map_mul _ q₁ q₂ }
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q fun v ↦ ?_
    simp [QuotientGroup.map_mk]
  map_mul' x y := by
    ext q
    refine QuotientGroup.induction_on q fun v ↦ ?_
    simp [QuotientGroup.map_mk]

@[simp]
theorem quotientAction_mk {V U : Type*} [Group V] [Group U] (φ : U →* MulAut V)
    {W : Subgroup V} {L : Subgroup U} (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W) (ℓ : L) (v : V) :
    quotientAction φ hW_norm hW_inv ℓ (QuotientGroup.mk v) =
      QuotientGroup.mk (φ ℓ.1 v) :=
  rfl

/-- Forward image of a subgroup $H \le V \rtimes_\phi U$ in $(V/W) \rtimes_{\bar{\phi}} L$. -/
noncomputable def quotientStratumForward {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (W : Subgroup V) (L : Subgroup U)
    (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W)
    (H : Subgroup (V ⋊[φ] U)) :
    Subgroup ((V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) where
  carrier := { q | ∃ g ∈ H, ∃ hg : g.right ∈ L,
    q = ⟨QuotientGroup.mk g.left, ⟨g.right, hg⟩⟩ }
  one_mem' := ⟨1, H.one_mem, L.one_mem, by ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, hr₁, rfl⟩ ⟨g₂, hg₂, hr₂, rfl⟩
    refine ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, L.mul_mem hr₁ hr₂, ?_⟩
    ext
    · simp [SemidirectProduct.mul_left]
    · rfl
  inv_mem' := by
    rintro _ ⟨g, hg, hr, rfl⟩
    refine ⟨g⁻¹, H.inv_mem hg, L.inv_mem hr, ?_⟩
    ext
    · simp only [SemidirectProduct.inv_left]
      rfl
    · rfl

theorem mem_quotientStratumForward_iff {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (W : Subgroup V) (L : Subgroup U)
    (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W)
    (H : Subgroup (V ⋊[φ] U))
    (q : (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) :
    q ∈ quotientStratumForward φ W L hW_norm hW_inv H ↔
      ∃ g ∈ H, ∃ hg : g.right ∈ L, q = ⟨QuotientGroup.mk g.left, ⟨g.right, hg⟩⟩ :=
  Iff.rfl

/-- Pullback of a subgroup $\bar{H} \le (V/W) \rtimes_{\bar{\phi}} L$ to $V \rtimes_\phi U$. -/
noncomputable def quotientStratumBackward {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (W : Subgroup V) (L : Subgroup U)
    (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W)
    (Hbar : Subgroup ((V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L)) :
    Subgroup (V ⋊[φ] U) where
  carrier := { g | ∃ hg : g.right ∈ L,
    (⟨QuotientGroup.mk g.left, ⟨g.right, hg⟩⟩ :
      (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) ∈ Hbar }
  one_mem' := by
    refine ⟨L.one_mem, ?_⟩
    have h1 : (SemidirectProduct.inr ⟨(1 : U), L.one_mem⟩ :
        (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) = 1 := by
      ext <;> simp
    simpa using h1 ▸ Hbar.one_mem
  mul_mem' := by
    rintro g₁ g₂ ⟨hr₁, hg₁⟩ ⟨hr₂, hg₂⟩
    refine ⟨L.mul_mem hr₁ hr₂, ?_⟩
    have hmul : (⟨QuotientGroup.mk (g₁ * g₂).left, ⟨(g₁ * g₂).right, L.mul_mem hr₁ hr₂⟩⟩ :
        (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) =
        ⟨QuotientGroup.mk g₁.left, ⟨g₁.right, hr₁⟩⟩ *
        ⟨QuotientGroup.mk g₂.left, ⟨g₂.right, hr₂⟩⟩ := by
      ext
      · simp [SemidirectProduct.mul_left]
      · rfl
    rw [hmul]
    exact Hbar.mul_mem hg₁ hg₂
  inv_mem' := by
    rintro g ⟨hr, hg⟩
    refine ⟨L.inv_mem hr, ?_⟩
    have hinv : (⟨QuotientGroup.mk g⁻¹.left, ⟨g⁻¹.right, L.inv_mem hr⟩⟩ :
        (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) =
        (⟨QuotientGroup.mk g.left, ⟨g.right, hr⟩⟩ :
          (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L)⁻¹ := by
      ext
      · simp only [SemidirectProduct.inv_left]
        rfl
      · rfl
    rw [hinv]
    exact Hbar.inv_mem hg

theorem mem_quotientStratumBackward_iff {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (W : Subgroup V) (L : Subgroup U)
    (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W)
    (Hbar : Subgroup ((V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L))
    (g : V ⋊[φ] U) :
    g ∈ quotientStratumBackward φ W L hW_norm hW_inv Hbar ↔
      ∃ hg : g.right ∈ L,
        (⟨QuotientGroup.mk g.left, ⟨g.right, hg⟩⟩ :
          (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) ∈ Hbar :=
  Iff.rfl

/-- **Quotient reduction bijection** (`arXiv:2512.24546`, Section 3): when $W \trianglelefteq V$
is $L$-invariant, factoring out $W$ induces a bijection
$S_{W, L}(V \rtimes_\phi U) \simeq S_{\{1\}, L}((V/W) \rtimes_{\bar{\phi}} L)$. -/
noncomputable def semidirectSubgroupStratumEquivQuotient {V U : Type*} [Group V] [Group U]
    (φ : U →* MulAut V) (W : Subgroup V) (L : Subgroup U)
    (hW_norm : W.Normal)
    (hW_inv : ∀ ℓ ∈ L, W.map (φ ℓ : V →* V) = W) :
    semidirectSubgroupStratum (φ := φ) W L ≃
      semidirectSubgroupStratum (φ := quotientAction φ hW_norm hW_inv) ⊥ (⊤ : Subgroup L) where
  toFun H := by
    refine ⟨quotientStratumForward φ W L hW_norm hW_inv H.1, ?_, ?_⟩
    · ext vbar
      refine QuotientGroup.induction_on vbar fun v ↦ ?_
      rw [Subgroup.mem_comap, mem_quotientStratumForward_iff]
      simp only [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      constructor
      · rintro ⟨g, hg, _, hgeq⟩
        have hgr : g.right = 1 := congrArg (fun z ↦ z.right.1) hgeq.symm
        have hv_eq : (QuotientGroup.mk v : V ⧸ W) = QuotientGroup.mk g.left :=
          congrArg SemidirectProduct.left hgeq
        have hvw : g.left⁻¹ * v ∈ W := QuotientGroup.eq.mp hv_eq.symm
        have hvw' : SemidirectProduct.inl (φ := φ) (g.left⁻¹ * v) ∈ H.1 := by
          rwa [← Subgroup.mem_comap (f := SemidirectProduct.inl (φ := φ)), H.2.1]
        have hg_left_mem : SemidirectProduct.inl (φ := φ) g.left ∈ H.1 := by
          have heq : SemidirectProduct.inl (φ := φ) g.left = g := by ext <;> simp [hgr]
          rwa [heq]
        have hv_mem : SemidirectProduct.inl (φ := φ) v ∈ H.1 := by
          have heq : SemidirectProduct.inl (φ := φ) v =
              SemidirectProduct.inl g.left * SemidirectProduct.inl (g.left⁻¹ * v) := by
            ext <;> simp
          rw [heq]
          exact H.1.mul_mem hg_left_mem hvw'
        have hvW : v ∈ W := by
          rw [← H.2.1, Subgroup.mem_comap (f := SemidirectProduct.inl (φ := φ))]
          exact hv_mem
        exact hvW
      · intro hvW
        have hv_mem : SemidirectProduct.inl (φ := φ) v ∈ H.1 := by
          rw [← Subgroup.mem_comap (f := SemidirectProduct.inl (φ := φ)), H.2.1]
          exact hvW
        exact ⟨SemidirectProduct.inl v, hv_mem, L.one_mem, by ext <;> simp⟩
    · ext u
      rw [Subgroup.mem_map]
      simp only [mem_quotientStratumForward_iff, SemidirectProduct.rightHom_eq_right,
        Subgroup.mem_top, iff_true]
      have hu' : u.1 ∈ H.1.map SemidirectProduct.rightHom := H.2.2.symm ▸ u.2
      obtain ⟨g, hg, hgu⟩ := Subgroup.mem_map.mp hu'
      have hgr : g.right = u.1 := hgu
      refine ⟨⟨QuotientGroup.mk g.left, u⟩, ⟨g, hg, hgr ▸ u.2, ?_⟩, rfl⟩
      ext
      · rfl
      · exact hgr.symm
  invFun Hbar := by
    refine ⟨quotientStratumBackward φ W L hW_norm hW_inv Hbar.1, ?_, ?_⟩
    · ext v
      rw [Subgroup.mem_comap, mem_quotientStratumBackward_iff]
      constructor
      · rintro ⟨_, hv⟩
        have hv' : (QuotientGroup.mk v : V ⧸ W) ∈ Hbar.1.comap SemidirectProduct.inl := by
          rw [Subgroup.mem_comap]
          exact hv
        rw [Hbar.2.1, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hv'
        exact hv'
      · intro hvW
        refine ⟨L.one_mem, ?_⟩
        have hv1 : (QuotientGroup.mk v : V ⧸ W) = 1 := (QuotientGroup.eq_one_iff v).mpr hvW
        have h1 : (SemidirectProduct.inr ⟨(1 : U), L.one_mem⟩ :
            (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) = 1 := by
          ext <;> simp
        simpa [hv1] using h1 ▸ Hbar.1.one_mem
    · ext u
      rw [Subgroup.mem_map]
      simp only [mem_quotientStratumBackward_iff, SemidirectProduct.rightHom_eq_right]
      constructor
      · rintro ⟨g, ⟨hr, _⟩, rfl⟩
        exact hr
      · intro hu
        have hu' : (⟨u, hu⟩ : L) ∈ Hbar.1.map SemidirectProduct.rightHom :=
          Hbar.2.2.symm ▸ Subgroup.mem_top (⟨u, hu⟩ : L)
        obtain ⟨q, hq, hqu⟩ := Subgroup.mem_map.mp hu'
        obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective q.left
        refine ⟨⟨v, u⟩, ⟨hu, ?_⟩, rfl⟩
        have hq_eq : (⟨QuotientGroup.mk v, ⟨u, hu⟩⟩ :
            (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) = q := by
          ext
          · simp [hv]
          · exact congrArg Subtype.val hqu.symm
        rwa [hq_eq]
  left_inv H := by
    apply Subtype.ext
    ext g
    rw [mem_quotientStratumBackward_iff]
    constructor
    · rintro ⟨_, hg⟩
      rw [mem_quotientStratumForward_iff] at hg
      obtain ⟨h, hh, _, hgeq⟩ := hg
      have hgr : g.right = h.right := congrArg (fun z ↦ z.right.1) hgeq
      have hq : (QuotientGroup.mk g.left : V ⧸ W) = QuotientGroup.mk h.left :=
        congrArg SemidirectProduct.left hgeq
      have hdiffW : g.left * h.left⁻¹ ∈ W := by
        simpa [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp hq)
      rw [← H.2.1, Subgroup.mem_comap (f := SemidirectProduct.inl (φ := φ))] at hdiffW
      have hgh_inv : g * h⁻¹ = SemidirectProduct.inl (g.left * h.left⁻¹) := by
        ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hgr]
      have hgh_mem : g * h⁻¹ ∈ H.1 := by
        rw [hgh_inv]
        exact hdiffW
      simpa using H.1.mul_mem hgh_mem hh
    · intro hg
      have hr : g.right ∈ L := H.2.2 ▸ Subgroup.mem_map_of_mem SemidirectProduct.rightHom hg
      refine ⟨hr, ?_⟩
      rw [mem_quotientStratumForward_iff]
      exact ⟨g, hg, hr, rfl⟩
  right_inv Hbar := by
    apply Subtype.ext
    ext q
    rw [mem_quotientStratumForward_iff]
    constructor
    · rintro ⟨g, hg, _, rfl⟩
      rw [mem_quotientStratumBackward_iff] at hg
      exact hg.2
    · intro hq
      obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective q.left
      refine ⟨⟨v, q.right.1⟩, ?_, q.right.2, ?_⟩
      · rw [mem_quotientStratumBackward_iff]
        refine ⟨q.right.2, ?_⟩
        have hq_eq : (⟨QuotientGroup.mk v, ⟨q.right.1, q.right.2⟩⟩ :
            (V ⧸ W) ⋊[quotientAction φ hW_norm hW_inv] L) = q := by
          ext
          · simp [hv]
          · rfl
        rwa [hq_eq]
      · ext
        · simp [hv]
        · rfl

/-- Cardinality of any subgroup in the stratum $S_{W,L}(G)$ (`arXiv:2512.24546`, Section 3):
$|H| = |W| \cdot |L|$ from the short exact sequence $1 \to W \to H \to L \to 1$. -/
theorem natCard_eq_mul_of_mem_semidirectSubgroupStratum {V U : Type*} [Group V] [Group U]
    {φ : U →* MulAut V} {W : Subgroup V} {L : Subgroup U} {H : Subgroup (V ⋊[φ] U)}
    (hH : H ∈ semidirectSubgroupStratum (φ := φ) W L) :
    Nat.card H = Nat.card W * Nat.card L := by
  let res : H →* L :=
    { toFun := fun h ↦ ⟨h.1.right, hH.2 ▸ Subgroup.mem_map_of_mem SemidirectProduct.rightHom h.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hsurj : Function.Surjective res := by
    rintro ⟨u, hu⟩
    have hu' : u ∈ H.map SemidirectProduct.rightHom := hH.2.symm ▸ hu
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hu'
    exact ⟨⟨g, hg⟩, Subtype.ext rfl⟩
  have hker : res.ker = (W.map SemidirectProduct.inl).subgroupOf H := by
    ext ⟨g, hg⟩
    simp only [res, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
      OneMemClass.coe_one, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · intro hgr
      refine ⟨g.left, ?_, by ext <;> simp [hgr]⟩
      rw [← hH.1]
      change SemidirectProduct.inl g.left ∈ H
      convert hg using 1
      ext <;> simp [hgr]
    · rintro ⟨w, _, hweq⟩
      exact congrArg SemidirectProduct.right hweq.symm
  have hW_card : Nat.card ((W.map SemidirectProduct.inl).subgroupOf H) = Nat.card W := by
    let eW : W ≃ (W.map SemidirectProduct.inl).subgroupOf H :=
      { toFun := fun w ↦
          ⟨⟨SemidirectProduct.inl w.1, by
              have hw : w.1 ∈ H.comap SemidirectProduct.inl := by rw [hH.1]; exact w.2
              exact hw⟩,
            Subgroup.mem_subgroupOf.mpr ⟨w.1, w.2, rfl⟩⟩
        invFun := fun z ↦
          ⟨z.1.1.left, by
            obtain ⟨w, hw, hweq⟩ := Subgroup.mem_subgroupOf.mp z.2
            have hwl : w = z.1.1.left := congrArg SemidirectProduct.left hweq
            rwa [← hwl]⟩
        left_inv := fun w ↦ Subtype.ext rfl
        right_inv := fun z ↦ by
          obtain ⟨w, _, hweq⟩ := Subgroup.mem_subgroupOf.mp z.2
          have hwl : w = z.1.1.left := congrArg SemidirectProduct.left hweq
          apply Subtype.ext; apply Subtype.ext; dsimp only
          rwa [← hwl] }
    exact (Nat.card_congr eW).symm
  have hquot := Subgroup.card_eq_card_quotient_mul_card_subgroup res.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hsurj).toEquiv,
    hker, hW_card, mul_comm] at hquot
  exact hquot

/-! ### 2. Canonical Subgroups $A_i \le H$, $B_j \le K$ and Norm Endomorphisms $N_{i,j}$
(Fact 3.1) -/

/-- Canonical subgroup $A_i = \langle a^{p^{m-i}} \rangle \le
\mathrm{Multiplicative}(\mathbb{Z}/p^m\mathbb{Z})$ of order $p^i$ (`arXiv:2512.24546`,
Section 3). -/
def subgpA (p m i : ℕ) : Subgroup (Multiplicative (ZMod (p ^ m))) :=
  Subgroup.zpowers (Multiplicative.ofAdd ((p ^ (m - i) : ℕ) : ZMod (p ^ m)))

/-- Canonical subgroup $B_j = \langle b^{p^{n-j}} \rangle \le
\mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ of order $p^j$ (`arXiv:2512.24546`,
Section 3). -/
def subgpB (p n j : ℕ) : Subgroup (Multiplicative (ZMod (p ^ n))) :=
  Subgroup.zpowers (Multiplicative.ofAdd ((p ^ (n - j) : ℕ) : ZMod (p ^ n)))

theorem natCard_subgpA {p m i : ℕ} (hp : p.Prime) (hi : i ≤ m) :
    Nat.card (subgpA p m i) = p ^ i := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [subgpA, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_coe _ (pow_ne_zero m hp.ne_zero)]
  have hdvd : p ^ (m - i) ∣ p ^ m := Nat.pow_dvd_pow p (Nat.sub_le m i)
  rw [Nat.gcd_eq_right hdvd, Nat.pow_div (Nat.sub_le m i) hp.pos, Nat.sub_sub_self hi]

theorem natCard_subgpB {p n j : ℕ} (hp : p.Prime) (hj : j ≤ n) :
    Nat.card (subgpB p n j) = p ^ j :=
  natCard_subgpA hp hj

/-- Every subgroup of $\mathrm{Multiplicative}(\mathbb{Z}/p^m\mathbb{Z})$ equals $A_i$ for a unique
$0 \le i \le m$. -/
theorem existsUnique_subgpA_eq {p m : ℕ} (hp : p.Prime)
    (W : Subgroup (Multiplicative (ZMod (p ^ m)))) :
    ∃! i, i ≤ m ∧ W = subgpA p m i := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hcardG : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdvd_card : Nat.card W ∣ p ^ m := by
    simpa [hcardG] using Subgroup.card_subgroup_dvd_card W
  obtain ⟨i, hi_le, hi_card⟩ := (Nat.dvd_prime_pow hp).mp hdvd_card
  refine ⟨i, ⟨hi_le, ?_⟩, fun i' ⟨hi'_le, hi'_eq⟩ ↦ ?_⟩
  · have hle : subgpA p m i ≤ W := by
      rw [subgpA, Subgroup.zpowers_le]
      obtain ⟨q, hq⟩ := hdvd_card
      have hpow_mem : ∀ x : Multiplicative (ZMod (p ^ m)), x ^ q ∈ W := by
        intro x
        have h1 : (QuotientGroup.mk x : Multiplicative (ZMod (p ^ m)) ⧸ W) ^ q = 1 := by
          have hidx : Nat.card (Multiplicative (ZMod (p ^ m)) ⧸ W) = q := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup W
            have hcardG' : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ i * q := by
              rw [hcardG, hq, hi_card]
            rw [hcardG', hi_card, mul_comm] at hmul
            exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) hmul.symm
          rw [← hidx]
          exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard _)
        rw [← QuotientGroup.mk_pow] at h1
        exact (QuotientGroup.eq_one_iff _).mp h1
      have hq_eq : q = p ^ (m - i) := by
        have h2 : p ^ i * q = p ^ i * p ^ (m - i) := by
          calc p ^ i * q = Nat.card W * q := by rw [hi_card]
            _ = p ^ m := hq.symm
            _ = p ^ (i + (m - i)) := by rw [Nat.add_sub_of_le hi_le]
            _ = p ^ i * p ^ (m - i) := pow_add p i (m - i)
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h2
      have hgen : (Multiplicative.ofAdd (1 : ZMod (p ^ m))) ^ (p ^ (m - i)) =
          Multiplicative.ofAdd ((p ^ (m - i) : ℕ) : ZMod (p ^ m)) := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      rw [← hgen, ← hq_eq]
      exact hpow_mem _
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hi_card, natCard_subgpA hp hi_le])).symm
  · have h1 : p ^ i' = p ^ i := by
      rw [← natCard_subgpA hp hi'_le, ← hi'_eq, hi_card]
    exact Nat.pow_right_injective hp.two_le h1

/-- Every subgroup $A_i$ is invariant under the conjugation action of `SplitMetacyclicGroup`. -/
theorem subgpA_action_invariant {p m n : ℕ} (hp : p.Prime)
    {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) (i : ℕ) (ℓ : Multiplicative (ZMod (p ^ n))) :
    (subgpA p m i).map
      (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu ℓ :
        Multiplicative (ZMod (p ^ m)) →* Multiplicative (ZMod (p ^ m))) =
      subgpA p m i := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  ext x
  simp only [subgpA, Subgroup.mem_map, MonoidHom.coe_ofClass, Subgroup.mem_zpowers_iff]
  let y : ℤ := ZMod.cast (Multiplicative.toAdd ℓ)
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z * (ZMod.cast ((u ^ y : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) : ℤ), ?_⟩
    rw [← ofAdd_toAdd ℓ, ← ofAdd_zsmul, ← ofAdd_zsmul, SplitMetacyclicGroup.action_ofAdd]
    congr 1
    simp only [y, zsmul_eq_mul, Int.cast_mul, ZMod.intCast_zmod_cast]
    ring
  · rintro ⟨z, rfl⟩
    refine ⟨Multiplicative.ofAdd ((z * (ZMod.cast ((u ^ (-y) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) :
        ℤ)) • ((p ^ (m - i) : ℕ) : ZMod (p ^ m))), ⟨_, rfl⟩, ?_⟩
    rw [← ofAdd_toAdd ℓ, SplitMetacyclicGroup.action_ofAdd, ← ofAdd_zsmul]
    congr 1
    simp only [y, zsmul_eq_mul, Int.cast_mul, ZMod.intCast_zmod_cast]
    have hinv : ((u ^ (ZMod.cast (Multiplicative.toAdd ℓ) : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
        ((u ^ (-(ZMod.cast (Multiplicative.toAdd ℓ) : ℤ)) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    calc ((u ^ (ZMod.cast (Multiplicative.toAdd ℓ) : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
          ((z : ZMod (p ^ m)) *
            ((u ^ (-(ZMod.cast (Multiplicative.toAdd ℓ) : ℤ)) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
            ((p ^ (m - i) : ℕ) : ZMod (p ^ m)))
        = (((u ^ (ZMod.cast (Multiplicative.toAdd ℓ) : ℤ) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
            ((u ^ (-(ZMod.cast (Multiplicative.toAdd ℓ) : ℤ)) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) *
            (z : ZMod (p ^ m)) * ((p ^ (m - i) : ℕ) : ZMod (p ^ m)) := by ring
      _ = (z : ZMod (p ^ m)) * ((p ^ (m - i) : ℕ) : ZMod (p ^ m)) := by rw [hinv, one_mul]

/-- The scalar multiplier $u_{i,j} \equiv k^{p^{n-j}} \pmod{p^{m-i}}$ (`arXiv:2512.24546`,
Section 3, equation (3.4) `eq:Tijformula`). -/
def kernelMultiplier (p m n i j : ℕ) (_hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) : ZMod (p ^ (m - i)) :=
  ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le m i)) (ZMod (p ^ (m - i)))
    ((u ^ (p ^ (n - j)) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))

/-- Unfolding equation for `kernelMultiplier`. -/
theorem kernelMultiplier_def (p m n i j : ℕ) (hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) :
    kernelMultiplier p m n i j hi u =
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le m i)) (ZMod (p ^ (m - i)))
        ((u ^ (p ^ (n - j)) : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := rfl

/-- The norm sum $S_{i,j} = \sum_{\nu=0}^{p^j-1} u_{i,j}^\nu \in \mathbb{Z}/p^{m-i}\mathbb{Z}$
(`arXiv:2512.24546`, Section 3, equation (3.5) `eq:Nijdefi`). -/
def kernelNormSum (p m n i j : ℕ) (hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) : ZMod (p ^ (m - i)) :=
  ∑ ν ∈ Finset.range (p ^ j), (kernelMultiplier p m n i j hi u) ^ ν

/-- Unfolding equation for `kernelNormSum`. -/
theorem kernelNormSum_def (p m n i j : ℕ) (hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) :
    kernelNormSum p m n i j hi u =
      ∑ ν ∈ Finset.range (p ^ j), (kernelMultiplier p m n i j hi u) ^ ν := rfl

/-- The norm endomorphism $N_{i,j}(x) = S_{i,j} x$ on $\mathbb{Z}/p^{m-i}\mathbb{Z}$
(`arXiv:2512.24546`, Section 3, equation (3.5) `eq:Nijdefi`). -/
def kernelNormHom (p m n i j : ℕ) (hi : i ≤ m) (u : (ZMod (p ^ m))ˣ) :
    ZMod (p ^ (m - i)) →+ ZMod (p ^ (m - i)) :=
  AddMonoidHom.mulLeft (kernelNormSum p m n i j hi u)

/-- Canonical isomorphism $M_i = \mathrm{Multiplicative}(\mathbb{Z}/p^m\mathbb{Z}) / A_i \simeq
\mathrm{Multiplicative}(\mathbb{Z}/p^{m-i}\mathbb{Z})$ induced by reduction modulo $p^{m-i}$. -/
noncomputable def quotientSubgpAMulEquiv {p m i : ℕ} (hp : p.Prime) (hi : i ≤ m) :
    (Multiplicative (ZMod (p ^ m)) ⧸ subgpA p m i) ≃*
      Multiplicative (ZMod (p ^ (m - i))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - i)) := ⟨pow_ne_zero (m - i) hp.ne_zero⟩
  let castM : Multiplicative (ZMod (p ^ m)) →* Multiplicative (ZMod (p ^ (m - i))) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le m i)) (ZMod (p ^ (m - i)))).toAddMonoidHom
  have hsurj : Function.Surjective castM := fun y ↦ by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective
      (Nat.pow_dvd_pow p (Nat.sub_le m i)) (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, by simpa [castM] using congrArg Multiplicative.ofAdd hx⟩
  have hker : castM.ker = subgpA p m i := by
    have hle : subgpA p m i ≤ castM.ker := by
      rw [subgpA, Subgroup.zpowers_le, MonoidHom.mem_ker]
      ext
      change ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le m i)) (ZMod (p ^ (m - i)))
        ((p ^ (m - i) : ℕ) : ZMod (p ^ m)) = 0
      rw [map_natCast, ZMod.natCast_self]
    apply (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup castM.ker
    have hcard1 : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcard2 : Nat.card (Multiplicative (ZMod (p ^ m)) ⧸ castM.ker) = p ^ (m - i) := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective castM hsurj).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcard1' : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ (m - i) * p ^ i := by
      rw [hcard1, ← pow_add, Nat.sub_add_cancel hi]
    rw [hcard1', hcard2, mul_comm] at h1
    rw [mul_comm (p ^ i)] at h1
    have hcard_ker : Nat.card castM.ker = p ^ i :=
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (m - i)) h1).symm
    rw [hcard_ker, natCard_subgpA hp hi]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective castM hsurj)

@[simp]
theorem quotientSubgpAMulEquiv_mk {p m i : ℕ} (hp : p.Prime) (hi : i ≤ m)
    (v : Multiplicative (ZMod (p ^ m))) :
    Multiplicative.toAdd (quotientSubgpAMulEquiv hp hi (QuotientGroup.mk v)) =
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le m i)) (ZMod (p ^ (m - i)))
        (Multiplicative.toAdd v) :=
  rfl

/-- **Fact 3.1** (`arXiv:2512.24546`, Section 3, `fac:Z1-kernel-Nij`, equation (3.6)):
for $0 \le i \le m$ and $0 \le j \le n$, the 1-cocycle group $Z^1(B_j, M_i)$ is in bijection
with $\ker(N_{i,j}) = \{ x \in \mathbb{Z}/p^{m-i}\mathbb{Z} \mid S_{i,j} x = 0 \}$. -/
noncomputable def crossedHomEquivKernelNij {p m n i j : ℕ} (hp : p.Prime)
    (hi : i ≤ m) (hj : j ≤ n) {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) :
    SemidirectCrossedHom
      (quotientAction (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu)
        (L := subgpB p n j) inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _))
      (⊤ : Subgroup (subgpB p n j)) ≃
      (kernelNormHom p m n i j hi u).ker := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (p ^ (m - i)) := ⟨pow_ne_zero (m - i) hp.ne_zero⟩
  let eqM := quotientSubgpAMulEquiv hp hi
  let genB : (⊤ : Subgroup (subgpB p n j)) :=
    ⟨⟨Multiplicative.ofAdd ((p ^ (n - j) : ℕ) : ZMod (p ^ n)), Subgroup.mem_zpowers _⟩,
      Subgroup.mem_top _⟩
  let uij := kernelMultiplier p m n i j hi u
  let Sij := kernelNormSum p m n i j hi u
  have hu_pow_gen : (u ^ (ZMod.cast ((p ^ (n - j) : ℕ) : ZMod (p ^ n)) : ℤ) : (ZMod (p ^ m))ˣ) =
      u ^ (p ^ (n - j)) := by
    have hmod : (((p ^ (n - j) : ℕ) : ZMod (p ^ n)).cast : ℤ) ≡ ((p ^ (n - j) : ℕ) : ℤ)
        [ZMOD ((p ^ n : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      exact ZMod.intCast_zmod_cast ((p ^ (n - j) : ℕ) : ZMod (p ^ n))
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have h1 : (((p ^ (n - j) : ℕ) : ZMod (p ^ n)).cast : ℤ) =
        ((p ^ (n - j) : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * q := by linarith
    rw [h1, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hu, one_zpow, mul_one]
  have hact_genB : ∀ q : Multiplicative (ZMod (p ^ m)) ⧸ subgpA p m i,
      Multiplicative.toAdd (eqM (quotientAction
        (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu) (L := subgpB p n j)
        inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _) genB.1 q)) =
        uij * Multiplicative.toAdd (eqM q) := by
    intro q
    refine QuotientGroup.induction_on q fun v ↦ ?_
    have hv : v = Multiplicative.ofAdd (Multiplicative.toAdd v) := (ofAdd_toAdd v).symm
    dsimp only [eqM, genB]
    rw [quotientAction_mk, quotientSubgpAMulEquiv_mk, quotientSubgpAMulEquiv_mk]
    conv_lhs => rw [hv, SplitMetacyclicGroup.action_ofAdd, toAdd_ofAdd]
    rw [hu_pow_gen, map_mul, Units.val_pow_eq_pow_val]
    rfl
  have hcoc_pow : ∀ (f : SemidirectCrossedHom
      (quotientAction (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu) (L := subgpB p n j)
        inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _))
      (⊤ : Subgroup (subgpB p n j))) (r : ℕ),
      Multiplicative.toAdd (eqM (f (genB ^ r))) =
        (∑ ν ∈ Finset.range r, uij ^ ν) * Multiplicative.toAdd (eqM (f genB)) := by
    intro f r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', f.map_mul, map_mul, toAdd_mul, hact_genB, ih,
        Finset.sum_range_succ', ← mul_assoc, Finset.mul_sum]
      simp only [pow_zero, ← pow_succ']
      ring
  have hgenB_pow_pj : genB ^ (p ^ j) = 1 := by
    apply Subtype.ext; apply Subtype.ext
    ext
    simp only [genB, Subgroup.coe_pow, OneMemClass.coe_one, ← ofAdd_nsmul,
      nsmul_eq_mul, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hj, ZMod.natCast_self,
      ofAdd_zero]
  have hgenB_zpow_pj : genB ^ ((p ^ j : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast, hgenB_pow_pj]
  refine
    { toFun := fun f ↦
        ⟨Multiplicative.toAdd (eqM (f genB)), by
          rw [AddMonoidHom.mem_ker]
          change Sij * Multiplicative.toAdd (eqM (f genB)) = 0
          have h := hcoc_pow f (p ^ j)
          rw [hgenB_pow_pj, f.map_one, map_one, toAdd_one] at h
          exact h.symm⟩
      invFun := fun ⟨x, hx⟩ ↦
        { toFun := fun b ↦
            let r := (ZMod.val (Multiplicative.toAdd b.1.1)) / p ^ (n - j)
            eqM.symm (Multiplicative.ofAdd ((∑ ν ∈ Finset.range r, uij ^ ν) * x))
          map_mul' := fun b₁ b₂ ↦ ?_ }
      left_inv := ?_
      right_inv := ?_ }
  · have hSj_x : Sij * x = 0 := hx
    have hsum_mod : ∀ r₁ r₂ : ℕ, r₁ % p ^ j = r₂ % p ^ j →
        (∑ ν ∈ Finset.range r₁, uij ^ ν) * x = (∑ ν ∈ Finset.range r₂, uij ^ ν) * x := by
      have hblock : ∀ q : ℕ, (∑ ν ∈ Finset.range (q * p ^ j), uij ^ ν) * x = 0 := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, add_mul, ih, zero_add]
          have hshift : (∑ ν ∈ Finset.range (p ^ j), uij ^ (q * p ^ j + ν)) =
              uij ^ (q * p ^ j) * Sij := by
            dsimp only [Sij, kernelNormSum, uij]
            simp only [pow_add, Finset.mul_sum]
          rw [hshift, mul_assoc, hSj_x, mul_zero]
      have hgeom : (uij - 1) * Sij = uij ^ (p ^ j) - 1 := by
        dsimp only [Sij, kernelNormSum]
        induction (p ^ j) with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
      have hupj_x : uij ^ (p ^ j) * x = x := by
        have h1 : (uij ^ (p ^ j) - 1) * x = 0 := by
          rw [← hgeom, mul_assoc, hSj_x, mul_zero]
        linear_combination h1
      have huqpj_x : ∀ q : ℕ, uij ^ (q * p ^ j) * x = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, pow_add, mul_assoc, hupj_x, ih]
      have hdecomp : ∀ r : ℕ,
          (∑ ν ∈ Finset.range r, uij ^ ν) * x = (∑ ν ∈ Finset.range (r % p ^ j), uij ^ ν) * x := by
        intro r
        conv_lhs => rw [← Nat.div_add_mod r (p ^ j)]
        rw [Finset.sum_range_add, add_mul, Nat.mul_comm (p ^ j) (r / p ^ j), hblock, zero_add]
        have hrem : (∑ ν ∈ Finset.range (r % p ^ j), uij ^ (r / p ^ j * p ^ j + ν)) * x =
            (∑ ν ∈ Finset.range (r % p ^ j), uij ^ ν) * (uij ^ (r / p ^ j * p ^ j) * x) := by
          simp only [pow_add, ← Finset.mul_sum]
          ring
        rw [hrem, huqpj_x]
      intro r₁ r₂ hmod
      rw [hdecomp r₁, hdecomp r₂, hmod]
    have hb_div : ∀ b : (⊤ : Subgroup (subgpB p n j)),
        ∃ r < p ^ j, b = genB ^ r ∧ (Multiplicative.toAdd b.1.1).val / p ^ (n - j) = r := by
      intro b
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp b.1.2
      let r : ℕ := Int.natMod z (p ^ j)
      have hr_lt : r < p ^ j := Int.natMod_lt (pow_ne_zero j hp.ne_zero)
      have hbr : b = genB ^ r := by
        have hz_eq : genB ^ z = genB ^ r := by
          have hmod_nonneg : 0 ≤ z % ((p ^ j : ℕ) : ℤ) :=
            Int.emod_nonneg z (Int.natCast_ne_zero.mpr (pow_ne_zero j hp.ne_zero))
          have hr_z : (r : ℤ) = z % ((p ^ j : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          have hdiv : ((p ^ j : ℕ) : ℤ) ∣ z - (r : ℤ) :=
            ⟨z / ((p ^ j : ℕ) : ℤ), by
              rw [hr_z]
              linear_combination -Int.mul_ediv_add_emod z ((p ^ j : ℕ) : ℤ)⟩
          obtain ⟨q, hq⟩ := hdiv
          have hz' : z = (r : ℤ) + ((p ^ j : ℕ) : ℤ) * q := by linarith
          rw [hz', zpow_add, zpow_mul, hgenB_zpow_pj, one_zpow, mul_one, zpow_natCast]
        exact (Subtype.ext (Subtype.ext hz)).symm.trans hz_eq
      refine ⟨r, hr_lt, hbr, ?_⟩
      have hval : (Multiplicative.toAdd b.1.1).val = r * p ^ (n - j) := by
        have hlt : r * p ^ (n - j) < p ^ n := by
          calc r * p ^ (n - j) < p ^ j * p ^ (n - j) :=
                Nat.mul_lt_mul_of_pos_right hr_lt (pow_pos hp.pos _)
            _ = p ^ n := by rw [← pow_add, Nat.add_sub_of_le hj]
        have hcast : Multiplicative.toAdd b.1.1 = ((r * p ^ (n - j) : ℕ) : ZMod (p ^ n)) := by
          rw [hbr]
          simp only [genB, Subgroup.coe_pow, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
            Nat.cast_mul]
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    obtain ⟨r₁, _, hb₁, hdiv₁⟩ := hb_div b₁
    obtain ⟨r₂, _, hb₂, hdiv₂⟩ := hb_div b₂
    obtain ⟨r₁₂, _, hb₁₂, hdiv₁₂⟩ := hb_div (b₁ * b₂)
    dsimp only
    rw [hdiv₁, hdiv₂, hdiv₁₂]
    have hmod_r : r₁₂ % p ^ j = (r₁ + r₂) % p ^ j := by
      have hpow_eq : genB ^ r₁₂ = genB ^ (r₁ + r₂) := by
        rw [← hb₁₂, hb₁, hb₂, pow_add]
      have hmod_n : (r₁₂ * p ^ (n - j)) % p ^ n = ((r₁ + r₂) * p ^ (n - j)) % p ^ n := by
        have h1 := congrArg
          (fun g : (⊤ : Subgroup (subgpB p n j)) ↦ (Multiplicative.toAdd g.1.1).val) hpow_eq
        simp only [genB, Subgroup.coe_pow, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
          ← Nat.cast_mul, ZMod.val_natCast] at h1
        exact h1
      have hpn_eq : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hpn_eq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmod_n
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmod_n
    rw [hsum_mod r₁₂ (r₁ + r₂) hmod_r, Finset.sum_range_add, add_mul]
    have hact_pow : ∀ r : ℕ, Multiplicative.toAdd (eqM (quotientAction
        (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu) (L := subgpB p n j)
        inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _) (genB ^ r).1
        (eqM.symm (Multiplicative.ofAdd ((∑ ν ∈ Finset.range r₂, uij ^ ν) * x))))) =
        uij ^ r * ((∑ ν ∈ Finset.range r₂, uij ^ ν) * x) := by
      intro r
      induction r with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Subgroup.coe_mul, map_mul, MulAut.mul_apply, hact_genB, ih,
          pow_succ']
        ring
    have hact_b₁ : Multiplicative.toAdd (eqM (quotientAction
        (SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu) (L := subgpB p n j)
        inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _) b₁.1
        (eqM.symm (Multiplicative.ofAdd ((∑ ν ∈ Finset.range r₂, uij ^ ν) * x))))) =
        uij ^ r₁ * ((∑ ν ∈ Finset.range r₂, uij ^ ν) * x) := by
      rw [hb₁]
      exact hact_pow r₁
    apply eqM.injective
    apply Multiplicative.toAdd.injective
    rw [map_mul, toAdd_mul, MulEquiv.apply_symm_apply, toAdd_ofAdd, MulEquiv.apply_symm_apply,
      toAdd_ofAdd, hact_b₁]
    conv_lhs =>
      arg 2
      arg 1
      arg 2
      ext ν
      rw [pow_add]
    rw [← Finset.mul_sum, mul_assoc]
  · intro f
    ext b
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp b.1.2
    let r : ℕ := Int.natMod z (p ^ j)
    have hr_lt : r < p ^ j := Int.natMod_lt (pow_ne_zero j hp.ne_zero)
    have hbr : b = genB ^ r := by
      have hz_eq : genB ^ z = genB ^ r := by
        have hmod_nonneg : 0 ≤ z % ((p ^ j : ℕ) : ℤ) :=
          Int.emod_nonneg z (Int.natCast_ne_zero.mpr (pow_ne_zero j hp.ne_zero))
        have hr_z : (r : ℤ) = z % ((p ^ j : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        have hdiv : ((p ^ j : ℕ) : ℤ) ∣ z - (r : ℤ) :=
          ⟨z / ((p ^ j : ℕ) : ℤ), by
            rw [hr_z]
            linear_combination -Int.mul_ediv_add_emod z ((p ^ j : ℕ) : ℤ)⟩
        obtain ⟨q, hq⟩ := hdiv
        have hz' : z = (r : ℤ) + ((p ^ j : ℕ) : ℤ) * q := by linarith
        rw [hz', zpow_add, zpow_mul, hgenB_zpow_pj, one_zpow, mul_one, zpow_natCast]
      exact (Subtype.ext (Subtype.ext hz)).symm.trans hz_eq
    have hdiv : (Multiplicative.toAdd b.1.1).val / p ^ (n - j) = r := by
      have hlt : r * p ^ (n - j) < p ^ n := by
        calc r * p ^ (n - j) < p ^ j * p ^ (n - j) :=
              Nat.mul_lt_mul_of_pos_right hr_lt (pow_pos hp.pos _)
          _ = p ^ n := by rw [← pow_add, Nat.add_sub_of_le hj]
      have hcast : Multiplicative.toAdd b.1.1 = ((r * p ^ (n - j) : ℕ) : ZMod (p ^ n)) := by
        rw [hbr]
        simp only [genB, Subgroup.coe_pow, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
          Nat.cast_mul]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
    dsimp only
    rw [hdiv, ← hcoc_pow f r, ofAdd_toAdd, MulEquiv.symm_apply_apply, ← hbr]
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    dsimp only
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hx0 : x = 0 := by
        change Sij * x = 0 at hx
        simpa [Sij, kernelNormSum] using hx
      subst hx0
      simp
    · have hdiv : (Multiplicative.toAdd genB.1.1).val / p ^ (n - j) = 1 := by
        have hlt : p ^ (n - j) < p ^ n :=
          Nat.pow_lt_pow_right hp.one_lt (by omega)
        simp only [genB, toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.div_self (pow_pos hp.pos _)]
      rw [hdiv, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- **Corollary 3.2** (`arXiv:2512.24546`, Section 3, `cor:aptG-KerNij-eq`): for a prime $p$,
integers $m, n \ge 1$, a unit $u \in (\mathbb{Z}/p^m\mathbb{Z})^\times$ with $u^{p^n} = 1$,
and $t \ge 0$, the number of subgroups of $M(p^m, p^n, u)$ of order $p^t$ is
$$a_{p^t}\bigl(M(p^m, p^n, u)\bigr) =
  \sum_{i = \max\{0, t-n\}}^{\min\{t, m\}} |\ker(N_{i, t-i})|.$$ -/
theorem subgroupOrderCount_primePow_eq_sum_kernel {p m n : ℕ} (hp : p.Prime)
    {u : (ZMod (p ^ m))ˣ} (hu : u ^ (p ^ n) = 1) (t : ℕ) :
    subgroupOrderCount (SplitMetacyclicGroup (p ^ m) (p ^ n) u hu) (p ^ t) =
      ∑ i ∈ Finset.Icc (t - n) (min t m),
        if h : i ≤ m ∧ t - i ≤ n then
          Nat.card (kernelNormHom p m n i (t - i) h.1 u).ker
        else 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : Finite (SplitMetacyclicGroup (p ^ m) (p ^ n) u hu) :=
    Finite.of_equiv (Multiplicative (ZMod (p ^ m)) × Multiplicative (ZMod (p ^ n)))
      ⟨fun x ↦ ⟨x.1, x.2⟩, fun g ↦ (g.left, g.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let G := SplitMetacyclicGroup (p ^ m) (p ^ n) u hu
  let φ := SplitMetacyclicGroup.action (p ^ m) (p ^ n) u hu
  let S_t := { H : Subgroup G | Nat.card H = p ^ t }
  have hcount : subgroupOrderCount G (p ^ t) = Nat.card S_t := by
    rw [subgroupOrderCount_def]
    rfl
  let σ : S_t ≃ Σ i : Finset.Icc (t - n) (min t m),
      semidirectSubgroupStratum (φ := φ) (subgpA p m i.1) (subgpB p n (t - i.1)) :=
    { toFun := fun H ↦ by
        have exA := existsUnique_subgpA_eq hp (H.1.comap SemidirectProduct.inl)
        have exB := existsUnique_subgpA_eq hp (H.1.map SemidirectProduct.rightHom)
        let i := Classical.choose exA
        let j := Classical.choose exB
        have hi_spec := (Classical.choose_spec exA).1
        have hj_spec := (Classical.choose_spec exB).1
        have hmem : H.1 ∈ semidirectSubgroupStratum (φ := φ) (subgpA p m i) (subgpB p n j) :=
          ⟨hi_spec.2, hj_spec.2⟩
        have hcard := natCard_eq_mul_of_mem_semidirectSubgroupStratum hmem
        rw [H.2, natCard_subgpA hp hi_spec.1, natCard_subgpB hp hj_spec.1, ← pow_add] at hcard
        have hij : i + j = t := Nat.pow_right_injective hp.two_le hcard.symm
        have hi_mem : i ∈ Finset.Icc (t - n) (min t m) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hj_eq : j = t - i := by omega
        exact ⟨⟨i, hi_mem⟩, ⟨H.1, hj_eq ▸ hmem⟩⟩
      invFun := fun ⟨i, ⟨H, hH⟩⟩ ↦ by
        have hi_bounds := Finset.mem_Icc.mp i.2
        have hcard : Nat.card H = p ^ t := by
          rw [natCard_eq_mul_of_mem_semidirectSubgroupStratum hH,
            natCard_subgpA hp (by omega), natCard_subgpB hp (by omega), ← pow_add,
            show i.1 + (t - i.1) = t by omega]
        exact ⟨H, hcard⟩
      left_inv := fun H ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨H, hH⟩⟩ ↦ by
        have hi_bounds := Finset.mem_Icc.mp hi
        have exA := existsUnique_subgpA_eq hp (H.comap SemidirectProduct.inl)
        have hi_eq : Classical.choose exA = i :=
          ((Classical.choose_spec exA).2 i ⟨by omega, hH.1⟩).symm
        subst hi_eq
        rfl }
  rw [hcount, Nat.card_congr σ, Nat.card_sigma,
    Finset.sum_coe_sort (Finset.Icc (t - n) (min t m))
      (fun i ↦ Nat.card
        (semidirectSubgroupStratum (φ := φ) (subgpA p m i) (subgpB p n (t - i))))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_bounds := Finset.mem_Icc.mp hi
  have hcond : i ≤ m ∧ t - i ≤ n := ⟨by omega, by omega⟩
  rw [dite_eq_left hcond]
  let qact := quotientAction φ (L := subgpB p n (t - i)) inferInstance
    (fun _ _ ↦ subgpA_action_invariant hp hu i _)
  let eq1 := semidirectSubgroupStratumEquivQuotient φ (subgpA p m i) (subgpB p n (t - i))
    inferInstance (fun _ _ ↦ subgpA_action_invariant hp hu i _)
  let eq2 := semidirectBotStratumEquivCrossedHom qact (⊤ : Subgroup (subgpB p n (t - i)))
  let eq3 := crossedHomEquivKernelNij hp hcond.1 hcond.2 hu
  exact Nat.card_congr ((eq1.trans eq2).trans eq3)

/-- Unconditional non-trivial witness for `SemidirectCrossedHom`: a non-constant 1-cocycle
in $Z^1(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/8\mathbb{Z})$ for the non-abelian semidirect action
with $u = 3 \in (\mathbb{Z}/8\mathbb{Z})^\times$. -/
theorem semidirectCrossedHom_witness :
    let u : (ZMod (2 ^ 3))ˣ := Units.mkOfMulEqOne 3 3 (by decide)
    let hu : u ^ (2 ^ 1) = 1 := by decide
    let φ := SplitMetacyclicGroup.action (2 ^ 3) (2 ^ 1) u hu
    ∃ f : SemidirectCrossedHom φ (⊤ : Subgroup (Multiplicative (ZMod (2 ^ 1)))),
      f 1 ≠ f ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩ := by
  intro u hu φ
  refine ⟨{
    toFun := fun x ↦ Multiplicative.ofAdd ((2 * (Multiplicative.toAdd x.1).val : ℕ) : ZMod (2 ^ 3))
    map_mul' := fun ⟨x, _⟩ ⟨y, _⟩ ↦ by
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
      change Multiplicative.ofAdd ((2 * (x + y).val : ℕ) : ZMod (2 ^ 3)) =
        Multiplicative.ofAdd ((2 * x.val : ℕ) : ZMod (2 ^ 3)) *
          SplitMetacyclicGroup.action (2 ^ 3) (2 ^ 1) u hu (Multiplicative.ofAdd x)
            (Multiplicative.ofAdd ((2 * y.val : ℕ) : ZMod (2 ^ 3)))
      rw [SplitMetacyclicGroup.action_ofAdd, ← ofAdd_add]
      congr 1
      fin_cases x <;> fin_cases y <;> decide }, ?_⟩
  decide

end Papers.arxiv_2512_24546
