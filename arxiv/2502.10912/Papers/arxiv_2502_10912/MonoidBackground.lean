/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.Prelim

/-!
# Richardson--Springer Monoid Operators, Rank-One Fibers, and Root Types

Section 5.1 of Colarusso--Evens
(`arXiv:2502.10912`) over a field $K$ for $M \le \mathrm{GL}_n(K)$ acting on
`Module.CompleteFlag K n (Fin n → K)`.

## Main declarations

* `Papers.arxiv_2502_10912.swapGL`, `parabolicFiber`, `parabolicSaturation`,
  `isIrreducible_parabolicSaturation`: rank-one parabolic fibers $\pi_k^{-1}(\pi_k(Q))$ and their
  Zariski irreducibility.
* `Papers.arxiv_2502_10912.existsUnique_open_orbit_in_parabolicSaturation`, `rightMonoidOp`,
  `rightMonoidOp_mk_spec`: existence and uniqueness of the Zariski-open dense $M$-orbit
  $m(s_k) * Q$ in $\pi_k^{-1}(\pi_k(Q))$.
* `Papers.arxiv_2502_10912.fiberGroup`, `fiberOrbitEquivOnePoint`: Levi fiber subgroup
  $H(\alpha, F) \le \mathrm{GL}_2(K)$ and $\mathbb{P}^1(K)$-orbit correspondence.
* `Papers.arxiv_2502_10912.RootType`, `HasGL2RootType`, `HasRootType`,
  `hasRootType_orbit_invariant`, `hasGL2RootType_disjoint`: the five root types (`complexStable`,
  `noncompactImaginary`, `real`, `complexUnstable`, `compactImaginary`), their $\mathbb{P}^1(K)$
  characterizations, and mutual exclusivity.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 5.1
`\label{ss:monoidbackground}`):

* `\label{ss:monoidbackground}`: `parabolicFiber`, `parabolicSaturation`,
  `existsUnique_open_orbit_in_parabolicSaturation`, `rightMonoidOp`, `fiberGroup`,
  `fiberOrbitEquivOnePoint`.
* `\label{d:roottype}`: `RootType`, `HasGL2RootType`, `HasRootType`,
  `hasRootType_orbit_invariant`, `hasGL2RootType_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

/-! ### Rank-one parabolic fibers and saturation ($\pi_\alpha^{-1}(\pi_\alpha(Q))$) -/

section ParabolicFibers

variable (K : Type*) [Field K] {n : ℕ}

/-- Simple-reflection permutation matrix $s_k \in \mathrm{GL}_n(K)$ swapping $k$ and $k + 1$. -/
def swapGL (k : Fin (n - 1)) : GL (Fin n) K :=
  TauCeti.permutationGL (k := K) (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩)

/-- Definitional unfolding of `swapGL`. -/
theorem swapGL_def (k : Fin (n - 1)) : swapGL K k = TauCeti.permutationGL (k := K)
    (Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) := by rfl

/-- `swapGL K k` belongs to the $k$-th rank-one minimal parabolic subgroup $P_k$. -/
theorem swapGL_mem_minimalParabolic (k : Fin (n - 1)) : swapGL K k ∈ minimalParabolic n K k :=
  permutationGL_swap_mem_minimalParabolic n K k

/-- `minimalParabolicToGL2 n K k` sends `swapGL K k` to `TauCeti.GL2WeylElement K`. -/
@[simp, grind =] theorem minimalParabolicToGL2_swapGL (k : Fin (n - 1)) :
    minimalParabolicToGL2 n K k ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩ =
      TauCeti.GL2WeylElement K := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [minimalParabolicToGL2_apply, TauCeti.coe_gl2WeylElement]
  fin_cases i <;> fin_cases j <;> simp [swapGL, Fin.ext_iff]

/-- Rank-one parabolic fiber $\pi_k^{-1}(\pi_k(F)) = \{v p \cdot \mathcal{E} \mid p \in P_k\}$. -/
def parabolicFiber (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    Set (CompleteFlag K n (Fin n → K)) := {F' | ∃ v : GL (Fin n) K, v • stdCompleteFlag K n = F ∧
    ∃ p ∈ minimalParabolic n K k, (v * p) • stdCompleteFlag K n = F'}

/-- Definitional unfolding of `parabolicFiber`. -/
theorem parabolicFiber_def (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    parabolicFiber K k F = {F' | ∃ v : GL (Fin n) K, v • stdCompleteFlag K n = F ∧
      ∃ p ∈ minimalParabolic n K k, (v * p) • stdCompleteFlag K n = F'} := by rfl

variable {K}

/-- Membership in `parabolicFiber K k F` from any frame $v$ with $v \cdot \mathcal{E} = F$. -/
theorem mem_parabolicFiber_iff_of_eq {k : Fin (n - 1)} {F F' : CompleteFlag K n (Fin n → K)}
    {v : GL (Fin n) K} (hv : v • stdCompleteFlag K n = F) : F' ∈ parabolicFiber K k F ↔
      ∃ p ∈ minimalParabolic n K k, (v * p) • stdCompleteFlag K n = F' :=
  ⟨fun ⟨v', hv', p, hp, hF'⟩ ↦ ⟨(v⁻¹ * v') * p, mul_mem (upperTriangularGroup_le_minimalParabolic
      n K k (by rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, hv',
        ← hv, inv_smul_smul])) hp, by rw [show v * (v⁻¹ * v' * p) = v' * p by group, hF']⟩,
    fun h ↦ ⟨v, hv, h⟩⟩

/-- Every complete flag belongs to its own rank-one parabolic fiber. -/
@[simp] theorem self_mem_parabolicFiber (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    F ∈ parabolicFiber K k F := let ⟨v, hv⟩ := exists_gl_smul_stdCompleteFlag F
  (mem_parabolicFiber_iff_of_eq hv).2 ⟨1, one_mem _, by rwa [mul_one]⟩

/-- Left translation equivariance: $g \cdot \pi_k^{-1}(\pi_k(F)) = \pi_k^{-1}(\pi_k(g \cdot F))$. -/
theorem parabolicFiber_smul (k : Fin (n - 1)) (g : GL (Fin n) K)
    (F : CompleteFlag K n (Fin n → K)) :
    (fun F' ↦ g • F') '' parabolicFiber K k F = parabolicFiber K k (g • F) := by
  obtain ⟨v, hv⟩ := exists_gl_smul_stdCompleteFlag F; ext F'
  simp only [Set.mem_image, mem_parabolicFiber_iff_of_eq hv,
    mem_parabolicFiber_iff_of_eq (v := g * v) (by rw [mul_smul, hv])]
  exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, by rw [mul_assoc, mul_smul]⟩,
    by rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, by rw [← mul_smul, mul_assoc]⟩⟩

/-- Two rank-one parabolic fibers coincide iff the second flag lies in the first fiber. -/
theorem parabolicFiber_eq_iff (k : Fin (n - 1)) {F₁ F₂ : CompleteFlag K n (Fin n → K)} :
    parabolicFiber K k F₁ = parabolicFiber K k F₂ ↔ F₂ ∈ parabolicFiber K k F₁ := by
  refine ⟨fun h ↦ h ▸ self_mem_parabolicFiber k F₂, fun hmem ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_gl_smul_stdCompleteFlag F₁
  obtain ⟨p₀, hp₀, hp₀eq⟩ := (mem_parabolicFiber_iff_of_eq hv).1 hmem
  ext F'; rw [mem_parabolicFiber_iff_of_eq hv, mem_parabolicFiber_iff_of_eq hp₀eq]
  exact ⟨fun ⟨p, hp, e⟩ ↦ ⟨p₀⁻¹ * p, mul_mem (inv_mem hp₀) hp,
      by rw [mul_assoc, mul_inv_cancel_left, e]⟩,
    fun ⟨p, hp, e⟩ ↦ ⟨p₀ * p, mul_mem hp₀ hp, by rw [← mul_assoc, e]⟩⟩

variable (K)

/-- Parabolic saturation $\pi_k^{-1}(\pi_k(Q)) = \bigcup_{F \in Q} \pi_k^{-1}(\pi_k(F))$. -/
def parabolicSaturation (k : Fin (n - 1)) (Q : Set (CompleteFlag K n (Fin n → K))) :
    Set (CompleteFlag K n (Fin n → K)) := ⋃ F ∈ Q, parabolicFiber K k F

/-- Definitional unfolding of `parabolicSaturation`. -/
theorem parabolicSaturation_def (k : Fin (n - 1)) (Q : Set (CompleteFlag K n (Fin n → K))) :
    parabolicSaturation K k Q = ⋃ F ∈ Q, parabolicFiber K k F := by rfl

variable {K}

/-- For $Q = M \cdot (v \cdot \mathcal{E})$, $\pi_k^{-1}(\pi_k(Q)) = M v P_k \cdot \mathcal{E}$. -/
theorem parabolicSaturation_orbit (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1))
    (v : GL (Fin n) K) : parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)) =
      {F' | ∃ m ∈ M, ∃ p ∈ minimalParabolic n K k, (m * v * p) • stdCompleteFlag K n = F'} := by
  ext F'
  simp only [parabolicSaturation, Set.mem_iUnion, Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨_, ⟨m, hmF⟩, hF'⟩ ↦ let ⟨p, hp, e⟩ := (mem_parabolicFiber_iff_of_eq (v := m.1 * v)
      (by rw [mul_smul, ← Subgroup.smul_def, hmF])).1 hF'; ⟨m.1, m.2, p, hp, e⟩,
    fun ⟨m, hm, p, hp, hF'⟩ ↦ ⟨_, ⟨⟨m, hm⟩, rfl⟩, (mem_parabolicFiber_iff_of_eq (v := m * v)
      (by rw [Subgroup.smul_def, mul_smul])).2 ⟨p, hp, hF'⟩⟩⟩

/-- The parabolic saturation of an $M$-orbit is preserved by the $M$-action. -/
theorem smul_mem_parabolicSaturation_orbit {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {F F' : CompleteFlag K n (Fin n → K)} (m : M)
    (hF' : F' ∈ parabolicSaturation K k (MulAction.orbit M F)) :
    m • F' ∈ parabolicSaturation K k (MulAction.orbit M F) := by
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F; rw [parabolicSaturation_orbit] at hF' ⊢
  obtain ⟨m', hm', p, hp, rfl⟩ := hF'
  exact ⟨m.1 * m', mul_mem m.2 hm', p, hp, by simp only [Subgroup.smul_def, ← mul_smul, mul_assoc]⟩

/-- Over an infinite field $K$, if $M \le \mathrm{GL}_n(K)$ is Zariski-irreducible, then
$\pi_k^{-1}(\pi_k(M \cdot F))$ is Zariski-irreducible in `completeFlagZariskiTopology n K`. -/
theorem isIrreducible_parabolicSaturation [Infinite K] {M : Subgroup (GL (Fin n) K)}
    (hM : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K) (M : Set (GL (Fin n) K)))
    (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    @IsIrreducible (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (parabolicSaturation K k (MulAction.orbit M F)) := by
  let _ := glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F; rw [parabolicSaturation_orbit]
  refine ⟨⟨v • stdCompleteFlag K n, 1, one_mem M, 1, one_mem _, by simp⟩,
    fun U V hU hV ⟨_, ⟨m₁, hm₁, p₁, hp₁, rfl⟩, hU₁⟩ ⟨_, ⟨m₂, hm₂, p₂, hp₂, rfl⟩, hV₂⟩ ↦ ?_⟩
  let f (m p : GL (Fin n) K) := (m * v * p) • stdCompleteFlag K n
  have hR p : Continuous (f · p) := by
    simpa [f, Function.comp_def, glRightMulHomeomorph_apply, mul_assoc] using
      continuous_smul_stdCompleteFlag.comp (glRightMulHomeomorph (v * p)).continuous
  obtain ⟨m, hmM, hmA, hmB⟩ := hM.isPreirreducible (⋃ p : minimalParabolic n K k, (f · p.1) ⁻¹' U)
    (⋃ p : minimalParabolic n K k, (f · p.1) ⁻¹' V) (isOpen_iUnion fun p ↦ hU.preimage (hR p.1))
    (isOpen_iUnion fun p ↦ hV.preimage (hR p.1)) ⟨m₁, hm₁, Set.mem_iUnion.2 ⟨⟨p₁, hp₁⟩, hU₁⟩⟩
    ⟨m₂, hm₂, Set.mem_iUnion.2 ⟨⟨p₂, hp₂⟩, hV₂⟩⟩
  obtain ⟨pU, hpU⟩ := Set.mem_iUnion.1 hmA; obtain ⟨pV, hpV⟩ := Set.mem_iUnion.1 hmB
  have hL : Continuous (f m) := by
    simpa [f, Function.comp_def, glLeftMulHomeomorph_apply] using
      continuous_smul_stdCompleteFlag.comp (glLeftMulHomeomorph (m * v)).continuous
  obtain ⟨p, hpP, hpU', hpV'⟩ := (isIrreducible_minimalParabolic (K := K) k).isPreirreducible
    (f m ⁻¹' U) (f m ⁻¹' V) (hU.preimage hL) (hV.preimage hL) ⟨pU.1, pU.2, hpU⟩ ⟨pV.1, pV.2, hpV⟩
  exact ⟨f m p, ⟨m, hmM, p, hpP, rfl⟩, hpU', hpV'⟩

end ParabolicFibers

/-! ### Richardson--Springer monoid operator $m(s_k) * Q$ -/

section MonoidOperator

variable {K : Type*} [Field K] {n : ℕ} {M : Subgroup (GL (Fin n) K)}
variable (hM : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K) (M : Set (GL (Fin n) K)))
variable (hfin : Finite (MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))))
variable (hlc : ∀ F : CompleteFlag K n (Fin n → K),
  @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
    (MulAction.orbit M F))
include hM hfin hlc

/-- Existence and uniqueness of the open dense $M$-orbit inside $\pi_k^{-1}(\pi_k(M \cdot F))$. -/
theorem existsUnique_open_orbit_in_parabolicSaturation [Infinite K] (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let S := parabolicSaturation K k (MulAction.orbit M F)
    ∃! Q : Set (CompleteFlag K n (Fin n → K)), (∃ F' ∈ S, MulAction.orbit M F' = Q) ∧
      (∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧ S ∩ U = Q) ∧ S ⊆ closure Q ∧
      ∀ V : Set (CompleteFlag K n (Fin n → K)), IsOpen V → (S ∩ V).Nonempty → (Q ∩ V).Nonempty :=
  let _ := completeFlagZariskiTopology n K
  AlgebraicGeometry.existsUnique_isOpen_orbit_of_isIrreducible_finite_isLocallyClosed
    (isIrreducible_parabolicSaturation hM k F)
    (fun _ _ hy ↦ smul_mem_parabolicSaturation_orbit _ hy)
    ((Set.finite_range fun q : MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) ↦
      MulAction.orbit M (Quotient.out q)).subset fun _ ⟨y, _, hy⟩ ↦ ⟨Quotient.mk'' y,
        hy ▸ MulAction.orbit_eq_iff.2 (Quotient.exact' (Quotient.out_eq'
          (Quotient.mk'' y : MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)))))⟩)
    fun y _ ↦ hlc y

/-- The Richardson--Springer monoid operator $m(s_k) * Q$ on $M \backslash \mathrm{Fl}_n(K^n)$. -/
noncomputable def rightMonoidOp [Infinite K] (k : Fin (n - 1)) :
    MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) →
      MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) := fun q ↦
  Quotient.mk'' (Classical.choose (existsUnique_open_orbit_in_parabolicSaturation
    hM hfin hlc k (Quotient.out q)).exists.choose_spec.1)

/-- Characteristic specification of `rightMonoidOp` on an orbit representative `F`. -/
theorem rightMonoidOp_mk_spec [Infinite K] (k : Fin (n - 1)) (F : CompleteFlag K n (Fin n → K)) :
    let _ := completeFlagZariskiTopology n K
    let S := parabolicSaturation K k (MulAction.orbit M F)
    ∃ F' ∈ S, rightMonoidOp hM hfin hlc k (Quotient.mk'' F) = Quotient.mk'' F' ∧
      (∃ U : Set (CompleteFlag K n (Fin n → K)), IsOpen U ∧ S ∩ U = MulAction.orbit M F') ∧
      S ⊆ closure (MulAction.orbit M F') := by
  let _ := completeFlagZariskiTopology n K
  let q : MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) := Quotient.mk'' F
  have hS : parabolicSaturation K k (MulAction.orbit M (Quotient.out q)) =
      parabolicSaturation K k (MulAction.orbit M F) :=
    by rw [MulAction.orbit_eq_iff.2 (Quotient.exact' (Quotient.out_eq' q))]
  let hex := existsUnique_open_orbit_in_parabolicSaturation hM hfin hlc k (Quotient.out q)
  have hF' := Classical.choose_spec hex.exists.choose_spec.1
  obtain ⟨U, hU, hUQ⟩ := hex.exists.choose_spec.2.1
  exact ⟨_, hS ▸ hF'.1, rfl, ⟨U, hU, by rw [← hS, hUQ, hF'.2]⟩,
    by rw [← hS, hF'.2]; exact hex.exists.choose_spec.2.2.1⟩

/-- Any relatively Zariski-open $M$-orbit in $\pi_k^{-1}(\pi_k(M \cdot F))$ equals
`rightMonoidOp ... (Quotient.mk'' F)`. -/
theorem rightMonoidOp_eq_of_isOpen [Infinite K] (k : Fin (n - 1))
    {F F' : CompleteFlag K n (Fin n → K)}
    (hmem : F' ∈ parabolicSaturation K k (MulAction.orbit M F))
    (hopen : ∃ U : Set (CompleteFlag K n (Fin n → K)),
      @IsOpen _ (completeFlagZariskiTopology n K) U ∧
        parabolicSaturation K k (MulAction.orbit M F) ∩ U = MulAction.orbit M F') :
    rightMonoidOp hM hfin hlc k (Quotient.mk'' F) = Quotient.mk'' F' := by
  let _ := completeFlagZariskiTopology n K
  obtain ⟨F₀, hF₀m, hF₀eq, hF₀o, _⟩ := rightMonoidOp_mk_spec hM hfin hlc k F
  have hex := existsUnique_open_orbit_in_parabolicSaturation hM hfin hlc k F
  have huniq {G} (hGm : G ∈ parabolicSaturation K k (MulAction.orbit M F)) (hGo : ∃ U,
      IsOpen U ∧ parabolicSaturation K k (MulAction.orbit M F) ∩ U = MulAction.orbit M G) :=
    let h := AlgebraicGeometry.subset_closure_and_inter_nonempty_of_isIrreducible_of_isOpen_inter
      (isIrreducible_parabolicSaturation hM k F) ⟨G, MulAction.mem_orbit_self G⟩ hGo
    hex.unique ⟨⟨G, hGm, rfl⟩, hGo, h.1, h.2⟩ hex.exists.choose_spec
  exact hF₀eq.trans (Quotient.sound' (MulAction.orbit_eq_iff.1
    ((huniq hF₀m hF₀o).trans (huniq hmem hopen).symm)))

end MonoidOperator

/-! ### Fiber subgroup $M_{\alpha, \mathfrak{b}'}$ and $\mathbb{P}^1$-orbit bijection -/

section FiberGroupAndP1

variable {K : Type*} [Field K] {n : ℕ}

/-- Fiber subgroup $M_{\alpha, \mathfrak{b}'} \le \mathrm{GL}_2(K)$: Levi image of
$v^{-1} M v \cap P_k$. -/
def fiberGroup (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1)) (v : GL (Fin n) K) :
    Subgroup (GL (Fin 2) K) :=
  ((M.comap (MulAut.conj v).toMonoidHom).subgroupOf (minimalParabolic n K k)).map
    (minimalParabolicToGL2 n K k)

/-- Definitional unfolding of `fiberGroup`. -/
theorem fiberGroup_def (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1)) (v : GL (Fin n) K) :
    fiberGroup M k v = ((M.comap (MulAut.conj v).toMonoidHom).subgroupOf
      (minimalParabolic n K k)).map (minimalParabolicToGL2 n K k) := by rfl

/-- Explicit membership characterization of `fiberGroup M k v`. -/
theorem mem_fiberGroup_iff {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)} {v : GL (Fin n) K}
    {A : GL (Fin 2) K} : A ∈ fiberGroup M k v ↔
      ∃ p : minimalParabolic n K k, v * p.1 * v⁻¹ ∈ M ∧ minimalParabolicToGL2 n K k p = A := by
  simp [fiberGroup, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
    MulAut.conj_apply]

/-- Conjugation of `fiberGroup M k v` under $v \mapsto m v p$ ($m \in M$, $p \in P_k$). -/
theorem fiberGroup_conj_of_mem_minimalParabolic {M : Subgroup (GL (Fin n) K)}
    {k : Fin (n - 1)} {v v' m : GL (Fin n) K} (hm : m ∈ M) (p : minimalParabolic n K k)
    (hv' : v' = m * v * p.1) : fiberGroup M k v' =
      (fiberGroup M k v).map (MulAut.conj (minimalParabolicToGL2 n K k p⁻¹)).toMonoidHom := by
  ext A
  simp only [mem_fiberGroup_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨q, hqM, hqA⟩ ↦ ⟨_, ⟨p * q * p⁻¹, ?_, rfl⟩,
      by simp only [map_mul, map_inv, ← hqA]; group⟩, fun ⟨_, ⟨q, hqM, rfl⟩, hqA⟩ ↦
      ⟨p⁻¹ * q * p, ?_, by rw [map_mul, map_mul, map_inv, ← hqA, map_inv]; group⟩⟩
  · exact (show v * (p * q * p⁻¹ : minimalParabolic n K k).1 * v⁻¹ = m⁻¹ * (v' * q.1 * v'⁻¹) * m by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hv']; group) ▸
      mul_mem (mul_mem (inv_mem hm) hqM) hm
  · exact (show v' * (p⁻¹ * q * p : minimalParabolic n K k).1 * v'⁻¹ = m * (v * q.1 * v⁻¹) * m⁻¹ by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hv']; group) ▸
      mul_mem (mul_mem hm hqM) (inv_mem hm)

/-- Conjugation of `fiberGroup M k v` under $v \mapsto m v b$ ($m \in M$, $b \in B_n$). -/
theorem fiberGroup_conj_of_same_orbit {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v v' m b : GL (Fin n) K} (hm : m ∈ M) (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) K)
    (hv' : v' = m * v * b) : fiberGroup M k v' =
      (fiberGroup M k v).map (MulAut.conj (minimalParabolicToGL2 n K k
        ⟨b⁻¹, upperTriangularGroup_le_minimalParabolic n K k (inv_mem hb)⟩)).toMonoidHom :=
  fiberGroup_conj_of_mem_minimalParabolic hm
    ⟨b, upperTriangularGroup_le_minimalParabolic n K k hb⟩ hv'

/-- Two flags $(v p_1) \cdot \mathcal{E}$ and $(v p_2) \cdot \mathcal{E}$ lie in the same
$M$-orbit iff their $\mathbb{P}^1$-images lie in the same `fiberGroup M k v`-orbit. -/
theorem same_orbit_parabolicFiber_iff [DecidableEq K] (M : Subgroup (GL (Fin n) K))
    (k : Fin (n - 1)) (v : GL (Fin n) K) (p₁ p₂ : minimalParabolic n K k) :
    (Quotient.mk'' ((v * p₁.1) • stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))) =
      Quotient.mk'' ((v * p₂.1) • stdCompleteFlag K n) ↔
      (Quotient.mk'' (minimalParabolicToGL2 n K k p₁ • (OnePoint.infty : OnePoint K)) :
          MulAction.orbitRel.Quotient (fiberGroup M k v) (OnePoint K)) =
        Quotient.mk'' (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) := by
  constructor <;> intro h
  · obtain ⟨m, hm⟩ := Quotient.exact' h
    change m.1 • ((v * p₂.1) • stdCompleteFlag K n) = (v * p₁.1) • stdCompleteFlag K n at hm
    have hstab : (v * p₁.1)⁻¹ * m.1 * (v * p₂.1) ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hm,
        inv_smul_smul]
    let bp : minimalParabolic n K k := ⟨_, upperTriangularGroup_le_minimalParabolic n K k hstab⟩
    let q : minimalParabolic n K k := ⟨v⁻¹ * m.1 * v, (show v⁻¹ * m.1 * v = p₁.1 * bp.1 * p₂.1⁻¹ by
      dsimp [bp]; group) ▸ mul_mem (mul_mem p₁.2 bp.2) (inv_mem p₂.2)⟩
    refine Quotient.sound' ⟨⟨minimalParabolicToGL2 n K k q, mem_fiberGroup_iff.2 ⟨q, by
      rw [show v * q.1 * v⁻¹ = m.1 by simp [q]; group]; exact m.2, rfl⟩⟩, ?_⟩
    change minimalParabolicToGL2 n K k q •
      (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) = _
    rw [← mul_smul, ← map_mul, show q * p₂ = p₁ * bp from Subtype.ext (by simp [q, bp]; group),
      map_mul, mul_smul, OnePoint.smul_infty_eq_self_iff.2
        (TauCeti.GL2Borel.mem_iff.1 ((minimalParabolicToGL2_mem_gl2Borel_iff k bp).2 hstab))]
  · obtain ⟨A, hA⟩ := Quotient.exact' h; obtain ⟨q, hqM, hqA⟩ := mem_fiberGroup_iff.1 A.2
    change A.1 • (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) = _ at hA
    rw [← hqA, ← mul_smul, ← map_mul] at hA
    have hstab : (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← minimalParabolicToGL2_mem_gl2Borel_iff, map_mul, map_inv,
        ← TauCeti.GL2Borel.stabilizer_infty K, MulAction.mem_stabilizer_iff, mul_smul, hA,
        inv_smul_smul]
    refine Quotient.sound' ⟨⟨v * q.1 * v⁻¹, hqM⟩, ?_⟩
    change (v * q.1 * v⁻¹) • ((v * p₂.1) • stdCompleteFlag K n) = _
    have hfix : (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 • stdCompleteFlag K n =
        stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 (by rwa [stabilizer_stdCompleteFlag])
    rw [← mul_smul, show (v * q.1 * v⁻¹) * (v * p₂.1) =
        (v * p₁.1) * (p₁⁻¹ * (q * p₂) : minimalParabolic n K k).1 by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group, mul_smul, hfix]

private def liftOnePointParabolic (k : Fin (n - 1)) (x : OnePoint K) : minimalParabolic n K k :=
  match x with
  | .infty => 1
  | .some c => gl2ToMinimalParabolic n K k (upperRightHom c * TauCeti.GL2WeylElement K)

private lemma minimalParabolicToGL2_liftOnePointParabolic [DecidableEq K] (k : Fin (n - 1))
    (x : OnePoint K) : minimalParabolicToGL2 n K k (liftOnePointParabolic k x) •
      (OnePoint.infty : OnePoint K) = x := by
  cases x with
  | infty => simp [liftOnePointParabolic]
  | coe c =>
    dsimp only [liftOnePointParabolic]
    rw [minimalParabolicToGL2_gl2ToMinimalParabolic, mul_smul, OnePoint.smul_infty_eq_ite]
    simp [OnePoint.smul_some_eq_ite]

/-- Every point of $\mathbb{P}^1(K)$ is obtained by applying `minimalParabolicToGL2 n K k p` to
$\infty$ for some $p \in P_k$. -/
theorem exists_minimalParabolic_smul_infty [DecidableEq K] (k : Fin (n - 1)) (x : OnePoint K) :
    ∃ p : minimalParabolic n K k,
      minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K) = x :=
  ⟨liftOnePointParabolic k x, minimalParabolicToGL2_liftOnePointParabolic k x⟩

/-- Canonical bijection between $M$-orbits in $\pi_k^{-1}(\pi_k(M \cdot (v \cdot \mathcal{E})))$
and `(fiberGroup M k v)`-orbits on $\mathbb{P}^1(K)$ (`OnePoint K`). -/
noncomputable def fiberOrbitEquivOnePoint [DecidableEq K] (M : Subgroup (GL (Fin n) K))
    (k : Fin (n - 1)) (v : GL (Fin n) K) :
    {q : MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) //
      ∃ F ∈ parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)),
        Quotient.mk'' F = q} ≃ MulAction.orbitRel.Quotient (fiberGroup M k v) (OnePoint K) :=
  (Equiv.ofBijective (Quotient.lift (fun x ↦
    (⟨Quotient.mk'' ((v * (liftOnePointParabolic k x).1) • stdCompleteFlag K n), _,
      (parabolicSaturation_orbit M k v).symm ▸ ⟨1, one_mem M,
        (liftOnePointParabolic k x).1, (liftOnePointParabolic k x).2, by rw [one_mul]⟩, rfl⟩ :
      {q : MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)) //
        ∃ F ∈ parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)),
          Quotient.mk'' F = q})) fun x y hrel ↦ Subtype.ext <|
    (same_orbit_parabolicFiber_iff M k v _ _).2
      (by simp_rw [minimalParabolicToGL2_liftOnePointParabolic]; exact Quotient.sound' hrel))
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ by
        have h1 := (same_orbit_parabolicFiber_iff M k v (liftOnePointParabolic k x)
          (liftOnePointParabolic k y)).1 (congrArg Subtype.val hxy)
        rwa [minimalParabolicToGL2_liftOnePointParabolic,
          minimalParabolicToGL2_liftOnePointParabolic] at h1) h, fun ⟨q, F, hF, hFq⟩ ↦ by
        rw [parabolicSaturation_orbit] at hF; obtain ⟨m, hm, p, hp, rfl⟩ := hF
        refine ⟨Quotient.mk'' (minimalParabolicToGL2 n K k ⟨p, hp⟩ • (OnePoint.infty : OnePoint K)),
          Subtype.ext ?_⟩
        change Quotient.mk'' ((v * (liftOnePointParabolic k _).1) • stdCompleteFlag K n) = q
        rw [(same_orbit_parabolicFiber_iff M k v _ ⟨p, hp⟩).2
          (by rw [minimalParabolicToGL2_liftOnePointParabolic]), ← hFq]
        exact Quotient.sound' ⟨⟨m⁻¹, inv_mem hm⟩,
          show m⁻¹ • ((m * v * p) • stdCompleteFlag K n) = (v * p) • stdCompleteFlag K n by
            rw [← mul_smul, show m⁻¹ * (m * v * p) = v * p by group]⟩⟩).symm

/-- Inverse evaluation of `fiberOrbitEquivOnePoint` on $\mathrm{proj}(p) \cdot \infty$. -/
@[simp, grind =] theorem fiberOrbitEquivOnePoint_symm_mk [DecidableEq K]
    (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1)) (v : GL (Fin n) K)
    (p : minimalParabolic n K k) : ((fiberOrbitEquivOnePoint M k v).symm
        (Quotient.mk'' (minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K)))).1 =
      Quotient.mk'' ((v * p.1) • stdCompleteFlag K n) :=
  (same_orbit_parabolicFiber_iff M k v _ p).2 (by rw [minimalParabolicToGL2_liftOnePointParabolic])

/-- Forward evaluation of `fiberOrbitEquivOnePoint` on `(v * p) • stdCompleteFlag K n`. -/
theorem fiberOrbitEquivOnePoint_mk [DecidableEq K] (M : Subgroup (GL (Fin n) K))
    (k : Fin (n - 1)) (v : GL (Fin n) K) (p : minimalParabolic n K k)
    (hmem : ∃ F ∈ parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)),
      Quotient.mk'' F = (Quotient.mk'' ((v * p.1) • stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K)))) :
    fiberOrbitEquivOnePoint M k v ⟨Quotient.mk'' ((v * p.1) • stdCompleteFlag K n), hmem⟩ =
      Quotient.mk'' (minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K)) :=
  (Equiv.eq_symm_apply _).1 (Subtype.ext (fiberOrbitEquivOnePoint_symm_mk M k v p).symm)

end FiberGroupAndP1

/-! ### $\mathrm{GL}_2(K)$ subgroups and root types -/

section GL2SubgroupsAndRootType

variable (K : Type*) [Field K]

/-- Upper unitriangular subgroup $U_2(K) \le \mathrm{GL}_2(K)$. -/
def gl2Unipotent : Subgroup (GL (Fin 2) K) where
  carrier := {g | ∃ t : K, g = upperRightHom t}
  one_mem' := ⟨0, (upperRightHom (R := K)).map_zero_eq_one.symm⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, upperRightHom.map_add_eq_mul]⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, inv_eq_of_mul_eq_one_right (by
    rw [← (upperRightHom (R := K)).map_add_eq_mul, add_neg_cancel,
      (upperRightHom (R := K)).map_zero_eq_one])⟩

/-- The diagonal split torus $T_2(K) \le \mathrm{GL}_2(K)$. -/
def gl2DiagTorus : Subgroup (GL (Fin 2) K) := TauCeti.diagonalTorus K 2

/-- Definitional unfolding of `gl2DiagTorus`. -/
theorem gl2DiagTorus_def : gl2DiagTorus K = TauCeti.diagonalTorus K 2 := by rfl

/-- `gl2Unipotent K` is contained in `TauCeti.GL2Borel K`. -/
theorem gl2Unipotent_le_gl2Borel : gl2Unipotent K ≤ TauCeti.GL2Borel K := by
  rintro _ ⟨t, rfl⟩; exact TauCeti.GL2Borel.upperRightHom_mem K t

/-- `gl2DiagTorus K` is contained in `TauCeti.GL2Borel K`. -/
theorem gl2DiagTorus_le_gl2Borel : gl2DiagTorus K ≤ TauCeti.GL2Borel K := fun _ hg ↦
  TauCeti.GL2Borel.mem_iff.2 ((TauCeti.mem_diagonalTorus_iff.1 hg) (by decide))

/-- The normalizer $N_{\mathrm{GL}_2(K)}(T_2(K)) = T_2(K) \sqcup T_2(K) w$. -/
def gl2DiagTorusNormalizer : Subgroup (GL (Fin 2) K) :=
  gl2DiagTorus K ⊔ Subgroup.closure {TauCeti.GL2WeylElement K}

/-- Definitional unfolding of `gl2DiagTorusNormalizer`. -/
theorem gl2DiagTorusNormalizer_def : gl2DiagTorusNormalizer K =
    gl2DiagTorus K ⊔ Subgroup.closure {TauCeti.GL2WeylElement K} := by rfl

/-- Lower unitriangular matrix $\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix}$. -/
def gl2LowerUnitriangular (t : K) : GL (Fin 2) K where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then t else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -t else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `gl2LowerUnitriangular K t`. -/
@[simp, grind =] theorem coe_gl2LowerUnitriangular (t : K) :
    ((gl2LowerUnitriangular K t : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then t else 0 := by rfl

/-- Action of `gl2LowerUnitriangular K t` on $\infty \in \mathbb{P}^1(K)$. -/
theorem gl2LowerUnitriangular_smul_infty [DecidableEq K] (t : K) :
    gl2LowerUnitriangular K t • (OnePoint.infty : OnePoint K) =
      if t = 0 then OnePoint.infty else ((t⁻¹ : K) : OnePoint K) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [one_div]

/-- `gl2LowerUnitriangular K 1` sends $\infty$ to $1 \in \mathbb{P}^1(K)$. -/
@[simp] theorem gl2LowerUnitriangular_one_smul_infty [DecidableEq K] :
    gl2LowerUnitriangular K 1 • (OnePoint.infty : OnePoint K) = ((1 : K) : OnePoint K) := by
  simp [gl2LowerUnitriangular_smul_infty]

/-- The five Richardson--Springer / Vogan root types. -/
inductive RootType : Type where
  | complexStable | complexUnstable | compactImaginary | noncompactImaginary | real
  deriving DecidableEq

variable {K}

/-- Membership in `gl2Unipotent K`: matrices `upperRightHom t`. -/
@[simp, grind =] theorem mem_gl2Unipotent_iff {g : GL (Fin 2) K} :
    g ∈ gl2Unipotent K ↔ ∃ t : K, g = upperRightHom t := Iff.rfl

/-- Entrywise membership in `gl2DiagTorus K`: diagonal matrices. -/
theorem mem_gl2DiagTorus_iff {g : GL (Fin 2) K} :
    g ∈ gl2DiagTorus K ↔ (g : Matrix (Fin 2) (Fin 2) K).IsDiag := TauCeti.mem_diagonalTorus_iff

/-- Parametric membership in `gl2DiagTorus K`: images of `TauCeti.diagGL`. -/
theorem mem_gl2DiagTorus_iff_exists {g : GL (Fin 2) K} : g ∈ gl2DiagTorus K ↔
    ∃ t : Fin 2 → Kˣ, TauCeti.diagGL t = g := TauCeti.mem_diagonalTorus_iff_exists_diagGL

/-- Root-type predicate on $H \le \mathrm{GL}_2(K)$ matching `\label{d:roottype}` via
$H' = H \cdot Z(\mathrm{GL}_2(K))$. -/
@[expose] def HasGL2RootType (H : Subgroup (GL (Fin 2) K)) (t : RootType) : Prop :=
  let H' := H ⊔ Subgroup.center (GL (Fin 2) K); match t with
  | .complexStable =>
      (∃ g : GL (Fin 2) K, gl2Unipotent K ≤ H'.map (MulAut.conj g).toMonoidHom ∧
        H'.map (MulAut.conj g).toMonoidHom ≤ TauCeti.GL2Borel K) ∧ H ≤ TauCeti.GL2Borel K
  | .complexUnstable =>
      (∃ g : GL (Fin 2) K, gl2Unipotent K ≤ H'.map (MulAut.conj g).toMonoidHom ∧
        H'.map (MulAut.conj g).toMonoidHom ≤ TauCeti.GL2Borel K) ∧ ¬ H ≤ TauCeti.GL2Borel K
  | .compactImaginary => H' = ⊤
  | .noncompactImaginary =>
      (∃ g : GL (Fin 2) K, gl2DiagTorus K ≤ H'.map (MulAut.conj g).toMonoidHom ∧
        H'.map (MulAut.conj g).toMonoidHom ≤ gl2DiagTorusNormalizer K) ∧ H ≤ TauCeti.GL2Borel K
  | .real =>
      (∃ g : GL (Fin 2) K, gl2DiagTorus K ≤ H'.map (MulAut.conj g).toMonoidHom ∧
        H'.map (MulAut.conj g).toMonoidHom ≤ gl2DiagTorusNormalizer K) ∧ ¬ H ≤ TauCeti.GL2Borel K

/-- Definition `\label{d:roottype}`: root type `t` of simple root $k$ for $M \cdot F$. -/
@[expose] def HasRootType {n : ℕ} (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) (t : RootType) : Prop :=
  ∀ v : GL (Fin n) K, v • stdCompleteFlag K n = F → HasGL2RootType (fiberGroup M k v) t

/-- Definitional unfolding of `HasRootType`. -/
theorem hasRootType_def {n : ℕ} (M : Subgroup (GL (Fin n) K)) (k : Fin (n - 1))
    (F : CompleteFlag K n (Fin n → K)) (t : RootType) : HasRootType M k F t ↔
    ∀ v : GL (Fin n) K, v • stdCompleteFlag K n = F → HasGL2RootType (fiberGroup M k v) t := Iff.rfl

private lemma center_le_gl2DiagTorus : Subgroup.center (GL (Fin 2) K) ≤ gl2DiagTorus K := by
  intro z hz
  obtain ⟨u, rfl⟩ :=
    (SetLike.ext_iff.1 (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K)) z).1
      hz
  exact mem_gl2DiagTorus_iff.2 fun i j hij ↦ by
    change Matrix.scalar (Fin 2) (u : K) i j = 0; simp [Matrix.scalar_apply, hij]

/-- The center $Z(\mathrm{GL}_2(K))$ is contained in `TauCeti.GL2Borel K`. -/
theorem center_le_gl2Borel : Subgroup.center (GL (Fin 2) K) ≤ TauCeti.GL2Borel K :=
  le_trans center_le_gl2DiagTorus (gl2DiagTorus_le_gl2Borel K)

private lemma mem_sup_center_iff (H : Subgroup (GL (Fin 2) K)) {x : GL (Fin 2) K} :
    x ∈ H ⊔ Subgroup.center (GL (Fin 2) K) ↔
      ∃ h ∈ H, ∃ z ∈ Subgroup.center (GL (Fin 2) K), h * z = x :=
  Subgroup.mem_sup_of_right_le_normalizer_left fun z hz ↦ Subgroup.mem_normalizer_iff.2 fun y ↦ by
    rw [← Subgroup.mem_center_iff.1 hz y, mul_inv_cancel_right]

private lemma map_conj_one (H : Subgroup (GL (Fin 2) K)) :
    H.map (MulAut.conj (1 : GL (Fin 2) K)).toMonoidHom = H := by ext x; simp

private lemma map_conj_sup_center (H : Subgroup (GL (Fin 2) K)) (g : GL (Fin 2) K) :
    (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g).toMonoidHom =
      H.map (MulAut.conj g).toMonoidHom ⊔ Subgroup.center (GL (Fin 2) K) := by
  rw [Subgroup.map_sup]; congr 1; ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [Subgroup.mem_center_iff.1 hz g, mul_inv_cancel_right],
    fun hx ↦ ⟨x, hx, by rw [Subgroup.mem_center_iff.1 hx g, mul_inv_cancel_right]⟩⟩

private lemma map_conj_comp (H : Subgroup (GL (Fin 2) K)) (g₁ g₂ : GL (Fin 2) K) :
    (H.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom =
      H.map (MulAut.conj (g₁ * g₂)).toMonoidHom := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by group⟩,
    by rintro ⟨h, hh, rfl⟩; exact ⟨g₂ * h * g₂⁻¹, ⟨h, hh, rfl⟩, by group⟩⟩

private lemma gl2Borel_entry_11_ne_zero {g : GL (Fin 2) K} (hg : g ∈ TauCeti.GL2Borel K) :
    (g : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := right_ne_zero_of_mul <| by
  simpa [Matrix.det_fin_two, TauCeti.GL2Borel.mem_iff.1 hg] using g.det_ne_zero

private lemma center_smul_onePoint [DecidableEq K] {z : GL (Fin 2) K}
    (hz : z ∈ Subgroup.center (GL (Fin 2) K)) (x : OnePoint K) : z • x = x := by
  obtain ⟨u, rfl⟩ :=
    (SetLike.ext_iff.1 (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K)) z).1
      hz
  cases x with
  | infty =>
    rw [OnePoint.smul_infty_eq_self_iff]
    change Matrix.scalar (Fin 2) (u : K) 1 0 = 0; simp [Matrix.scalar_apply]
  | coe t =>
    rw [OnePoint.smul_some_eq_ite]; change (if Matrix.scalar (Fin 2) (u : K) 1 0 * t +
      Matrix.scalar (Fin 2) (u : K) 1 1 = 0 then _ else _) = _
    simp [Matrix.scalar_apply, u.ne_zero]

private lemma upperRightHom_smul_coe [DecidableEq K] (t x : K) :
    upperRightHom t • (x : OnePoint K) = ((x + t : K) : OnePoint K) :=
  by rw [OnePoint.smul_some_eq_ite]; simp

private lemma gl2Weyl_smul_infty [DecidableEq K] :
    TauCeti.GL2WeylElement K • (OnePoint.infty : OnePoint K) = ((0 : K) : OnePoint K) :=
  by rw [OnePoint.smul_infty_eq_ite]; simp

private lemma gl2Weyl_smul_zero [DecidableEq K] :
    TauCeti.GL2WeylElement K • ((0 : K) : OnePoint K) = OnePoint.infty :=
  by rw [OnePoint.smul_some_eq_ite]; simp

private lemma gl2Borel_smul_coe_ne_infty [DecidableEq K] {g : GL (Fin 2) K}
    (hg : g ∈ TauCeti.GL2Borel K) (x : K) : g • (x : OnePoint K) ≠ OnePoint.infty := fun h ↦
  OnePoint.infty_ne_coe x <| ((inv_smul_smul g (x : OnePoint K)).symm.trans (congrArg (g⁻¹ • ·) h)
    |>.trans (OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (inv_mem hg)))).symm

/-- An element of $\mathrm{GL}_2(K)$ lies in `gl2DiagTorus K` iff it fixes $\infty$ and $0$. -/
theorem mem_gl2DiagTorus_iff_fix_infty_zero [DecidableEq K] {a : GL (Fin 2) K} :
    a ∈ gl2DiagTorus K ↔ a • (OnePoint.infty : OnePoint K) = OnePoint.infty ∧
      a • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
  refine ⟨fun ha ↦ let ⟨t, ht⟩ := mem_gl2DiagTorus_iff_exists.1 ha
      ⟨OnePoint.smul_infty_eq_self_iff.2 (by simp [← ht]),
        by rw [← ht, OnePoint.smul_some_eq_ite]; simp [(t 1).ne_zero]⟩, fun ⟨hI, h0⟩ ↦ ?_⟩
  have hB := TauCeti.GL2Borel.mem_iff.2 (OnePoint.smul_infty_eq_self_iff.1 hI)
  have h10 := TauCeti.GL2Borel.mem_iff.1 hB; have h11 := gl2Borel_entry_11_ne_zero hB
  rw [OnePoint.smul_some_eq_ite] at h0
  have h01 := (div_eq_zero_iff.1 (by simpa [h10, h11] using h0)).resolve_right h11
  exact mem_gl2DiagTorus_iff.2 fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
private lemma conj_smul_iff [DecidableEq K] {g h : GL (Fin 2) K} {p q : OnePoint K} :
    (g * h * g⁻¹) • p = q ↔ h • (g⁻¹ • p) = g⁻¹ • q := by
  rw [mul_smul, mul_smul]; exact ⟨fun e ↦ by simp [← e], fun e ↦ by simp [e]⟩
private lemma weyl_conj_mem_gl2DiagTorus {d : GL (Fin 2) K} (hd : d ∈ gl2DiagTorus K) :
    TauCeti.GL2WeylElement K * d * TauCeti.GL2WeylElement K ∈ gl2DiagTorus K := by
  classical
  have h := mem_gl2DiagTorus_iff_fix_infty_zero.1 hd
  exact mem_gl2DiagTorus_iff_fix_infty_zero.2
    ⟨by rw [mul_smul, mul_smul, gl2Weyl_smul_infty, h.2, gl2Weyl_smul_zero],
     by rw [mul_smul, mul_smul, gl2Weyl_smul_zero, h.1, gl2Weyl_smul_infty]⟩
private lemma mem_gl2DiagTorusNormalizer_iff_or {g : GL (Fin 2) K} : g ∈ gl2DiagTorusNormalizer K ↔
      g ∈ gl2DiagTorus K ∨ g * TauCeti.GL2WeylElement K ∈ gl2DiagTorus K := by
  let w := TauCeti.GL2WeylElement K; have hw2 : w * w = 1 := TauCeti.gl2WeylElement_mul_self K
  have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw2
  have hnorm : Subgroup.closure ({w} : Set (GL (Fin 2) K)) ≤
      Subgroup.normalizer (gl2DiagTorus K : Set (GL (Fin 2) K)) :=
    (Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 (Subgroup.mem_normalizer_iff.2 fun d ↦ by
      rw [hw_inv]; refine ⟨fun h ↦ weyl_conj_mem_gl2DiagTorus h, fun h ↦ ?_⟩
      have h' := weyl_conj_mem_gl2DiagTorus h
      rwa [mul_assoc w, mul_assoc (w * d) w w, hw2, mul_one, ← mul_assoc, hw2, one_mul] at h'))
  rw [gl2DiagTorusNormalizer_def, Subgroup.mem_sup_of_right_le_normalizer_left hnorm]
  have hcl (x : GL (Fin 2) K) : x ∈ Subgroup.closure ({w} : Set (GL (Fin 2) K)) ↔ x = 1 ∨ x = w :=
    ⟨Subgroup.closure_induction (fun _ h ↦ Or.inr (Set.mem_singleton_iff.1 h)) (Or.inl rfl)
      (fun _ _ _ _ ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hw2])
      (fun x _ ha ↦ ha.elim (fun hx ↦ Or.inl (by rw [hx, inv_one]))
        (fun hx ↦ Or.inr (by rw [hx, hw_inv]))),
     fun h ↦ h.elim (· ▸ one_mem _) (· ▸ Subgroup.subset_closure rfl)⟩
  exact ⟨fun ⟨d, hd, s, hs, hds⟩ ↦ ((hcl s).1 hs).elim
      (fun hs1 ↦ Or.inl (by rwa [← hds, hs1, mul_one]))
      (fun hsw ↦ Or.inr (by rwa [← hds, hsw, mul_assoc, hw2, mul_one])),
    fun h ↦ h.elim (fun hg ↦ ⟨g, hg, 1, one_mem _, mul_one g⟩)
      (fun hgw ↦ ⟨g * w, hgw, w, Subgroup.subset_closure rfl, by rw [mul_assoc, hw2, mul_one]⟩)⟩
private lemma mem_gl2DiagTorusNormalizer_iff_stab [DecidableEq K] {a : GL (Fin 2) K} :
    a ∈ gl2DiagTorusNormalizer K ↔
      a • (OnePoint.infty : OnePoint K) ∈ ({OnePoint.infty, ((0 : K) : OnePoint K)} : Set _) ∧
      a • ((0 : K) : OnePoint K) ∈ ({OnePoint.infty, ((0 : K) : OnePoint K)} : Set _) := by
  rw [mem_gl2DiagTorusNormalizer_iff_or]; refine ⟨fun ha ↦ ha.elim
    (fun h ↦ let ⟨h1, h2⟩ := mem_gl2DiagTorus_iff_fix_infty_zero.1 h; ⟨Or.inl h1, Or.inr h2⟩)
    (fun h ↦ let ⟨h1, h2⟩ := mem_gl2DiagTorus_iff_fix_infty_zero.1 h
      have haeq : a = (a * TauCeti.GL2WeylElement K) * TauCeti.GL2WeylElement K := by
        rw [mul_assoc, TauCeti.gl2WeylElement_mul_self, mul_one]
      ⟨Or.inr (Set.mem_singleton_iff.2 (by rw [haeq, mul_smul, gl2Weyl_smul_infty, h2])),
       Or.inl (by rw [haeq, mul_smul, gl2Weyl_smul_zero, h1])⟩), fun ⟨hI, h0⟩ ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI h0
  rcases hI with hI | hI <;> rcases h0 with h0 | h0 <;> first
    | exact (OnePoint.infty_ne_coe (0 : K) (smul_left_cancel a (hI.trans h0.symm))).elim
    | exact Or.inl (mem_gl2DiagTorus_iff_fix_infty_zero.2 ⟨hI, h0⟩)
    | exact Or.inr (mem_gl2DiagTorus_iff_fix_infty_zero.2
        ⟨by rw [mul_smul, gl2Weyl_smul_infty, h0], by rw [mul_smul, gl2Weyl_smul_zero, hI]⟩)

/-- Entrywise characterization of `gl2DiagTorusNormalizer K`: diagonal or antidiagonal matrices. -/
theorem mem_gl2DiagTorusNormalizer_iff {g : GL (Fin 2) K} : g ∈ gl2DiagTorusNormalizer K ↔
      ((g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) ∨
      ((g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) := by
  rw [mem_gl2DiagTorusNormalizer_iff_or, mem_gl2DiagTorus_iff, mem_gl2DiagTorus_iff]
  have hdiag (A : Matrix (Fin 2) (Fin 2) K) : A.IsDiag ↔ A 0 1 = 0 ∧ A 1 0 = 0 :=
    ⟨fun h ↦ ⟨h (by decide), h (by decide)⟩, fun ⟨h01, h10⟩ i j hij ↦
      by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h01 | exact h10⟩
  rw [hdiag, hdiag]; simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.coe_gl2WeylElement]

private lemma gl2DiagTorus_le_sup_center_of_trans [DecidableEq K] {H : Subgroup (GL (Fin 2) K)}
    (htr : ∀ u : Kˣ, ∃ h ∈ H, h ∈ gl2DiagTorus K ∧
      h • ((1 : K) : OnePoint K) = ((u : K) : OnePoint K)) :
    gl2DiagTorus K ≤ H ⊔ Subgroup.center (GL (Fin 2) K) := by
  intro d hd; obtain ⟨t, rfl⟩ := mem_gl2DiagTorus_iff_exists.1 hd
  obtain ⟨h, hh, hhT, hh1⟩ := htr (t 0 * (t 1)⁻¹)
  obtain ⟨s, rfl⟩ := mem_gl2DiagTorus_iff_exists.1 hhT; rw [OnePoint.smul_some_eq_ite] at hh1
  have hratio : (s 0 : K) = (t 0 : K) * (t 1 : K)⁻¹ * (s 1 : K) :=
    (div_eq_iff (s 1).ne_zero).1 (by simpa [(s 1).ne_zero] using hh1)
  exact (Units.ext (Matrix.ext fun i j ↦ by
    change (TauCeti.diagGL t : Matrix (Fin 2) (Fin 2) K) i j =
      ((TauCeti.diagGL s : Matrix (Fin 2) (Fin 2) K) *
        Matrix.diagonal (fun _ : Fin 2 ↦ ((t 1 * (s 1)⁻¹ : Kˣ) : K))) i j
    rw [Matrix.mul_diagonal]; fin_cases i <;> fin_cases j <;> simp [hratio] <;>
      field_simp [(s 1).ne_zero, (t 1).ne_zero]) :
    TauCeti.diagGL t = TauCeti.diagGL s * scalar (Fin 2) (t 1 * (s 1)⁻¹)) ▸
    mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right (TauCeti.scalar_mem_center _))
/-- If $T_2(K) \le H \sqcup Z(\mathrm{GL}_2(K))$, then $H \cap T_2(K)$ acts transitively on
$K^\times \subset \mathbb{P}^1(K)$. -/
theorem gl2DiagTorus_trans_nz [DecidableEq K] {H : Subgroup (GL (Fin 2) K)}
    (hT : gl2DiagTorus K ≤ H ⊔ Subgroup.center (GL (Fin 2) K)) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h ∈ H, h ∈ gl2DiagTorus K ∧ h • (a : OnePoint K) = (b : OnePoint K) := by
  let d := TauCeti.diagGL ![Units.mk0 (b * a⁻¹) (mul_ne_zero hb (inv_ne_zero ha)), 1]
  have hdT : d ∈ gl2DiagTorus K := mem_gl2DiagTorus_iff_exists.2 ⟨_, rfl⟩
  obtain ⟨h, hh, z, hz, hhz⟩ := (mem_sup_center_iff H).1 (hT hdT)
  refine ⟨h, hh, (show d * z⁻¹ = h by rw [← hhz]; group) ▸
      mul_mem hdT (inv_mem (center_le_gl2DiagTorus hz)), ?_⟩
  rw [← center_smul_onePoint hz (x := (a : OnePoint K)), ← mul_smul, hhz,
    OnePoint.smul_some_eq_ite]; simp [d, ha]
private lemma exists_gl2_smul_pair [DecidableEq K] {p₁ p₂ : OnePoint K} (hne : p₁ ≠ p₂) :
    ∃ g : GL (Fin 2) K, g • p₁ = OnePoint.infty ∧ g • p₂ = ((0 : K) : OnePoint K) := by
  cases p₁ with
  | infty => cases p₂ with
    | infty => exact (hne rfl).elim
    | coe b => exact ⟨upperRightHom (-b), OnePoint.smul_infty_eq_self_iff.2 (by simp),
        by rw [upperRightHom_smul_coe, add_neg_cancel]⟩
  | coe a => cases p₂ with
    | infty => exact ⟨TauCeti.GL2WeylElement K * upperRightHom (-a),
        by rw [mul_smul, upperRightHom_smul_coe, add_neg_cancel, gl2Weyl_smul_zero],
        by rw [mul_smul, OnePoint.smul_infty_eq_self_iff.2 (by simp), gl2Weyl_smul_infty]⟩
    | coe b =>
      have hab : a - b ≠ 0 := sub_ne_zero.2 fun h ↦ hne (congrArg OnePoint.some h)
      refine ⟨gl2LowerUnitriangular K (-(a - b)⁻¹) * upperRightHom (-b), ?_,
        by rw [mul_smul, upperRightHom_smul_coe, add_neg_cancel, OnePoint.smul_some_eq_ite]; simp⟩
      rw [mul_smul, upperRightHom_smul_coe, OnePoint.smul_some_eq_ite]
      simp [show -((a - b)⁻¹ * (a + -b)) + 1 = 0
        by rw [← sub_eq_add_neg, inv_mul_cancel₀ hab, neg_add_cancel]]
private lemma gl2DiagTorusNormalizer_orbit_of_conj [DecidableEq K] {H : Subgroup (GL (Fin 2) K)}
    {g : GL (Fin 2) K}
    (hT : gl2DiagTorus K ≤ (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g).toMonoidHom)
    (hN : (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g).toMonoidHom ≤
      gl2DiagTorusNormalizer K) :
    let p₁ := g⁻¹ • (OnePoint.infty : OnePoint K); let p₂ := g⁻¹ • ((0 : K) : OnePoint K)
    p₁ ≠ p₂ ∧ (∀ h ∈ H, h • p₁ ∈ ({p₁, p₂} : Set (OnePoint K)) ∧
      h • p₂ ∈ ({p₁, p₂} : Set (OnePoint K))) ∧
    ∀ x y : OnePoint K, x ≠ p₁ → x ≠ p₂ → y ≠ p₁ → y ≠ p₂ →
      ∃ h ∈ H, h • p₁ = p₁ ∧ h • p₂ = p₂ ∧ h • x = y := by
  refine ⟨fun h ↦ OnePoint.infty_ne_coe (0 : K) (smul_left_cancel g⁻¹ h), fun h hh ↦ ?_,
    fun x y hx1 hx2 hy1 hy2 ↦ ?_⟩
  · obtain ⟨hI, h0⟩ := mem_gl2DiagTorusNormalizer_iff_stab.1
      (hN (Subgroup.mem_map.2 ⟨h, Subgroup.mem_sup_left hh, rfl⟩))
    exact ⟨hI.imp conj_smul_iff.1 conj_smul_iff.1, h0.imp conj_smul_iff.1 conj_smul_iff.1⟩
  · cases ha : g • x with
    | infty => exact (hx1 (by rw [← ha, inv_smul_smul])).elim
    | coe a => cases hb : g • y with
      | infty => exact (hy1 (by rw [← hb, inv_smul_smul])).elim
      | coe b =>
        obtain ⟨_, ⟨h, hh, rfl⟩, haT, hab⟩ := gl2DiagTorus_trans_nz
          (H := H.map (MulAut.conj g).toMonoidHom) (by rwa [← map_conj_sup_center])
          (fun h ↦ hx2 (by rw [← h, ← ha, inv_smul_smul]))
          (fun h ↦ hy2 (by rw [← h, ← hb, inv_smul_smul]))
        obtain ⟨hI, h0⟩ := mem_gl2DiagTorus_iff_fix_infty_zero.1 haT
        exact ⟨h, hh, conj_smul_iff.1 hI, conj_smul_iff.1 h0, by
          simpa [inv_smul_smul] using conj_smul_iff.1
            (show (g * h * g⁻¹) • (g • x) = g • y by rw [ha, hb]; exact hab)⟩

/-- Conjugating a subgroup $H \le B_2(K)$ that fixes $p \in K$ and acts transitively on
$K \setminus \{p\}$ by `upperRightHom (-p)` normalizes $H \sqcup Z$ to `gl2DiagTorus K`. -/
theorem gl2DiagTorus_eq_of_fix_infty_and_point [DecidableEq K] {H : Subgroup (GL (Fin 2) K)}
    (hHB : H ≤ TauCeti.GL2Borel K) {p : K}
    (hpfix : ∀ h ∈ H, h • (p : OnePoint K) = (p : OnePoint K))
    (hptr : ∀ x y : K, x ≠ p → y ≠ p → ∃ h ∈ H, h • (x : OnePoint K) = (y : OnePoint K)) :
    H.map (MulAut.conj (upperRightHom (-p))).toMonoidHom ⊔ Subgroup.center (GL (Fin 2) K) =
      gl2DiagTorus K := by
  let g : GL (Fin 2) K := upperRightHom (-p); have hgB := TauCeti.GL2Borel.upperRightHom_mem K (-p)
  have hgconjT (h : GL (Fin 2) K) (hh : h ∈ H) : g * h * g⁻¹ ∈ gl2DiagTorus K :=
    mem_gl2DiagTorus_iff_fix_infty_zero.2 ⟨OnePoint.smul_infty_eq_self_iff.2
      (TauCeti.GL2Borel.mem_iff.1 (mul_mem (mul_mem hgB (hHB hh)) (inv_mem hgB))), by
      rw [← show g • (p : OnePoint K) = ((0 : K) : OnePoint K) by
        rw [upperRightHom_smul_coe, add_neg_cancel], mul_smul, mul_smul, inv_smul_smul,
        hpfix h hh]⟩
  refine le_antisymm (sup_le (by rintro _ ⟨h, hh, rfl⟩; exact hgconjT h hh) center_le_gl2DiagTorus)
    (gl2DiagTorus_le_sup_center_of_trans fun u ↦ ?_)
  obtain ⟨h, hh, hxy⟩ := hptr (p + 1) (p + (u : K)) (by simp)
    (fun h ↦ u.ne_zero (by linear_combination h))
  refine ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, hgconjT h hh, ?_⟩
  rw [mul_smul, mul_smul, ← show g • ((p + 1 : K) : OnePoint K) = ((1 : K) : OnePoint K) by
    rw [upperRightHom_smul_coe]; congr 1; ring, inv_smul_smul, hxy, upperRightHom_smul_coe]
  congr 1; ring

/-- `HasGL2RootType` is invariant under conjugation by any element of `TauCeti.GL2Borel K`. -/
theorem hasGL2RootType_map_conj_of_mem_gl2Borel {H : Subgroup (GL (Fin 2) K)} {b : GL (Fin 2) K}
    (hb : b ∈ TauCeti.GL2Borel K) (t : RootType) :
    HasGL2RootType (H.map (MulAut.conj b).toMonoidHom) t ↔ HasGL2RootType H t := by
  let Hb := H.map (MulAut.conj b).toMonoidHom
  have hB : Hb ≤ TauCeti.GL2Borel K ↔ H ≤ TauCeti.GL2Borel K :=
    ⟨fun h x hx ↦ (show b⁻¹ * (b * x * b⁻¹) * b = x by group) ▸
        mul_mem (mul_mem (inv_mem hb) (h ⟨x, hx, rfl⟩)) hb,
     by rintro h _ ⟨x, hx, rfl⟩; exact mul_mem (mul_mem hb (h hx)) (inv_mem hb)⟩
  have hconj (A C : Subgroup (GL (Fin 2) K)) :
      (∃ g, A ≤ (Hb ⊔ Subgroup.center _).map (MulAut.conj g).toMonoidHom ∧
        (Hb ⊔ Subgroup.center _).map (MulAut.conj g).toMonoidHom ≤ C) ↔
      (∃ g, A ≤ (H ⊔ Subgroup.center _).map (MulAut.conj g).toMonoidHom ∧
        (H ⊔ Subgroup.center _).map (MulAut.conj g).toMonoidHom ≤ C) := by
    simp_rw [Hb, ← map_conj_sup_center, map_conj_comp]
    exact ⟨fun ⟨g, h1, h2⟩ ↦ ⟨g * b, h1, h2⟩,
      fun ⟨g, h1, h2⟩ ↦ ⟨g * b⁻¹, by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2⟩⟩
  cases t with
  | complexStable | noncompactImaginary => dsimp [HasGL2RootType]; exact and_congr (hconj _ _) hB
  | complexUnstable | real => dsimp [HasGL2RootType]; exact and_congr (hconj _ _) hB.not
  | compactImaginary =>
    dsimp only [HasGL2RootType, Hb]; rw [← map_conj_sup_center]
    exact ⟨fun h ↦ eq_top_iff.2 fun x _ ↦ by
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (h.symm ▸ Subgroup.mem_top (b * x * b⁻¹))
      rwa [← mul_left_cancel (mul_right_cancel (hyx : b * y * b⁻¹ = b * x * b⁻¹))],
      fun h ↦ eq_top_iff.2 fun x _ ↦ Subgroup.mem_map.2
        ⟨b⁻¹ * x * b, h.symm ▸ Subgroup.mem_top _,
          by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩

/-- `HasRootType M k F t` can be checked on any single frame $v$ with $v \cdot \mathcal{E} = F$. -/
theorem hasRootType_iff_exists {n : ℕ} {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {F : CompleteFlag K n (Fin n → K)} {t : RootType} : HasRootType M k F t ↔
      ∃ v : GL (Fin n) K, v • stdCompleteFlag K n = F ∧ HasGL2RootType (fiberGroup M k v) t := by
  refine ⟨fun h ↦ let ⟨v, hv⟩ := exists_gl_smul_stdCompleteFlag F; ⟨v, hv, h v hv⟩, ?_⟩
  rintro ⟨v, hv, hvt⟩ v' hv'; have hb : v⁻¹ * v' ∈ TauCeti.upperTriangularGroup (Fin n) K := by
    rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_smul, hv', ← hv,
      inv_smul_smul]
  rw [fiberGroup_conj_of_same_orbit (v := v) (v' := v') (one_mem M) hb (by group)]
  exact (hasGL2RootType_map_conj_of_mem_gl2Borel
    ((minimalParabolicToGL2_mem_gl2Borel_iff k _).2 (inv_mem hb)) t).2 hvt

/-- Independence of root type from the point in an $M$-orbit. -/
theorem hasRootType_orbit_invariant {n : ℕ} {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {F : CompleteFlag K n (Fin n → K)} {m : GL (Fin n) K} (hm : m ∈ M) (t : RootType) :
    HasRootType M k (m • F) t ↔ HasRootType M k F t := by
  obtain ⟨v, rfl⟩ := exists_gl_smul_stdCompleteFlag F
  have hfg : fiberGroup M k (m * v) = fiberGroup M k v := by
    rw [fiberGroup_conj_of_mem_minimalParabolic (v := v) hm 1 (by simp), inv_one, map_one,
      map_conj_one]
  exact ⟨fun h ↦ hasRootType_iff_exists.2 ⟨v, rfl, hfg ▸ h (m * v) (mul_smul m v _)⟩,
    fun h ↦ hasRootType_iff_exists.2 ⟨m * v, mul_smul m v _, hfg.symm ▸ h v rfl⟩⟩

/-- $\mathbb{P}^1$-orbit characterization of **complex stable** roots: $H$ fixes $\infty$ and acts
transitively on $K \subset \mathbb{P}^1(K)$. -/
theorem hasGL2RootType_complexStable_iff_orbit [DecidableEq K] (H : Subgroup (GL (Fin 2) K)) :
    HasGL2RootType H .complexStable ↔
      H ≤ TauCeti.GL2Borel K ∧ ∀ x y : K, ∃ h ∈ H, h • (x : OnePoint K) = (y : OnePoint K) := by
  refine ⟨fun ⟨⟨g, hU, _⟩, hHB⟩ ↦ ⟨hHB, fun x y ↦ ?_⟩, fun ⟨hHB, htrans⟩ ↦ ?_⟩
  · have hgB : g ∈ TauCeti.GL2Borel K := by
      obtain ⟨u, hu, hgu⟩ := Subgroup.mem_map.1 (hU ⟨1, rfl⟩)
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgu
      have hfix : upperRightHom (1 : K) • (g • (OnePoint.infty : OnePoint K)) =
          g • (OnePoint.infty : OnePoint K) := by
        rw [← hgu, ← mul_smul, show g * u * g⁻¹ * g = g * u by group, mul_smul,
          OnePoint.smul_infty_eq_self_iff.2
            (TauCeti.GL2Borel.mem_iff.1 (sup_le hHB center_le_gl2Borel hu))]
      cases hgi : g • (OnePoint.infty : OnePoint K) with
      | infty => exact TauCeti.GL2Borel.mem_iff.2 (OnePoint.smul_infty_eq_self_iff.1 hgi)
      | coe t => rw [hgi, upperRightHom_smul_coe] at hfix; exact
          (one_ne_zero (by linear_combination OnePoint.coe_eq_coe.1 hfix)).elim
    have hcoe (z : K) : ∃ z' : K, g • (z : OnePoint K) = (z' : OnePoint K) :=
      by cases hz : g • (z : OnePoint K) with
      | infty => exact (gl2Borel_smul_coe_ne_infty hgB z hz).elim
      | coe z' => exact ⟨z', rfl⟩
    obtain ⟨x', hx⟩ := hcoe x; obtain ⟨y', hy⟩ := hcoe y
    obtain ⟨u, hu, hgu⟩ := Subgroup.mem_map.1 (hU ⟨y' - x', rfl⟩)
    obtain ⟨h, hh, z, hz, rfl⟩ := (mem_sup_center_iff H).1 hu
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgu
    have hstep : (g * (h * z) * g⁻¹) • (g • (x : OnePoint K)) = g • (y : OnePoint K) := by
      rw [hgu, hx, hy, upperRightHom_smul_coe, add_sub_cancel]
    exact ⟨h, hh, by simpa [inv_smul_smul, mul_smul, center_smul_onePoint hz] using
      conj_smul_iff.1 hstep⟩
  · refine ⟨⟨1, ?_, by rw [map_conj_one]; exact sup_le hHB center_le_gl2Borel⟩, hHB⟩
    rw [map_conj_one]; rintro _ ⟨t, rfl⟩
    by_cases hdiag :
        ∀ h ∈ H, (h : Matrix (Fin 2) (Fin 2) K) 0 0 = (h : Matrix (Fin 2) (Fin 2) K) 1 1
    · obtain ⟨h, hh, h0⟩ := htrans 0 t; have h10 := TauCeti.GL2Borel.mem_iff.1 (hHB hh)
      have ha := gl2Borel_entry_11_ne_zero (hHB hh); rw [OnePoint.smul_some_eq_ite] at h0
      have h01 := (div_eq_iff ha).1 (by simpa [h10, ha] using h0)
      let u := Units.mk0 ((h : Matrix (Fin 2) (Fin 2) K) 1 1) ha
      refine (mem_sup_center_iff H).2 ⟨h, hh, scalar (Fin 2) u⁻¹, TauCeti.scalar_mem_center u⁻¹,
        Units.ext (Matrix.ext fun i j ↦ ?_)⟩
      change (((h : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal (fun _ : Fin 2 ↦ (u⁻¹ : K)) :
        Matrix (Fin 2) (Fin 2) K)) i j = _
      rw [Matrix.mul_diagonal]; fin_cases i <;> fin_cases j <;> simp [hdiag h hh,
        show (h : Matrix (Fin 2) (Fin 2) K) 1 1 = u from rfl, h10, h01, upperRightHom]
    · push Not at hdiag; obtain ⟨h₀, hh₀, hne⟩ := hdiag
      have h10 := TauCeti.GL2Borel.mem_iff.1 (hHB hh₀)
      have hd₀ := gl2Borel_entry_11_ne_zero (hHB hh₀)
      let a₀ := (h₀ : Matrix (Fin 2) (Fin 2) K) 0 0; let b₀ := (h₀ : Matrix (Fin 2) (Fin 2) K) 0 1
      let d₀ := (h₀ : Matrix (Fin 2) (Fin 2) K) 1 1
      let c : K := b₀ / (d₀ - a₀); let s : K := t / (1 - a₀ / d₀)
      have hsub : 1 - a₀ / d₀ ≠ 0 :=
        fun h ↦ hne ((div_eq_one_iff_eq hd₀).1 (by linear_combination -h))
      have hbc : b₀ = c * (d₀ - a₀) := (div_mul_cancel₀ b₀ (sub_ne_zero.2 hne.symm)).symm
      have hsm₀ (x : K) : h₀ • (x : OnePoint K) = (((a₀ * x + b₀) / d₀ : K) : OnePoint K) := by
        simp only [OnePoint.smul_some_eq_ite, h10, zero_mul, zero_add, hd₀, ↓reduceIte]; rfl
      obtain ⟨h, hh, hhc⟩ := htrans c (c + s); let comm : GL (Fin 2) K := h * h₀ * h⁻¹ * h₀⁻¹
      have hcommH : comm ∈ H := mul_mem (mul_mem (mul_mem hh hh₀) (inv_mem hh)) (inv_mem hh₀)
      obtain ⟨u, hu⟩ := (TauCeti.GL2Borel.mem_ker_diag_iff ⟨comm, hHB hcommH⟩).1 <| by
        rw [MonoidHom.mem_ker, show (⟨comm, hHB hcommH⟩ : TauCeti.GL2Borel K) =
          ⟨h, hHB hh⟩ * ⟨h₀, hHB hh₀⟩ * ⟨h, hHB hh⟩⁻¹ * ⟨h₀, hHB hh₀⟩⁻¹ from Subtype.ext rfl,
          map_mul, map_mul, map_mul, map_inv, map_inv]; ext <;> simp [mul_comm]
      have hcomm_eq : comm = upperRightHom u :=
        by simpa [TauCeti.GL2Borel.coe_unipotentHom] using congrArg Subtype.val hu
      have hc_fix : h₀ • (c : OnePoint K) = (c : OnePoint K) := by
        rw [hsm₀, OnePoint.coe_eq_coe, div_eq_iff hd₀]; linear_combination hbc
      have hh₀y : h₀ • ((c + s : K) : OnePoint K) = ((c + (a₀ / d₀) * s : K) : OnePoint K) := by
        rw [hsm₀, OnePoint.coe_eq_coe, div_eq_iff hd₀, add_mul, mul_right_comm,
          div_mul_cancel₀ _ hd₀]; linear_combination hbc
      have hrel : (upperRightHom u * h₀ * h) • (c : OnePoint K) = ((c + s : K) : OnePoint K) := by
        rw [← hcomm_eq, show comm * h₀ * h = h * h₀ by dsimp only [comm]; group,
          mul_smul, hc_fix, hhc]
      rw [mul_smul, mul_smul, hhc, hh₀y, upperRightHom_smul_coe] at hrel
      rw [← show u = t by linear_combination OnePoint.coe_eq_coe.1 hrel + mul_div_cancel₀ t hsub,
        ← hcomm_eq]; exact Subgroup.mem_sup_left hcommH

/-- $\mathbb{P}^1$-orbit characterization of **complex unstable** roots: $H$ fixes $p \in K$ and
acts transitively on $\mathbb{P}^1(K) \setminus \{p\}$. -/
theorem hasGL2RootType_complexUnstable_iff_orbit [DecidableEq K] (H : Subgroup (GL (Fin 2) K)) :
    HasGL2RootType H .complexUnstable ↔
      ∃ p : K, (∀ h ∈ H, h • (p : OnePoint K) = (p : OnePoint K)) ∧
        ∀ x y : OnePoint K, x ≠ (p : OnePoint K) → y ≠ (p : OnePoint K) → ∃ h ∈ H, h • x = y := by
  refine ⟨fun ⟨⟨g, hU, hB⟩, hnB⟩ ↦ ?_, fun ⟨p, hpfix, hptr⟩ ↦ ?_⟩
  · obtain ⟨h1B, h1tr⟩ := (hasGL2RootType_complexStable_iff_orbit
      (H.map (MulAut.conj g).toMonoidHom)).1
      ⟨⟨1, by rwa [map_conj_one, ← map_conj_sup_center],
        by rwa [map_conj_one, ← map_conj_sup_center]⟩,
       le_trans le_sup_left ((map_conj_sup_center H g).symm ▸ hB)⟩
    have hfixg {h : GL (Fin 2) K} (hh : h ∈ H) :
        h • (g⁻¹ • (OnePoint.infty : OnePoint K)) = g⁻¹ • OnePoint.infty := conj_smul_iff.1
      (OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (h1B ⟨h, hh, rfl⟩)))
    cases hgp : g⁻¹ • (OnePoint.infty : OnePoint K) with
    | infty => exact (hnB fun h hh ↦ TauCeti.GL2Borel.mem_iff.2
        (OnePoint.smul_infty_eq_self_iff.1 (hgp ▸ hfixg hh))).elim
    | coe p =>
      refine ⟨p, fun h hh ↦ hgp ▸ hfixg hh, fun x y hx hy ↦ ?_⟩
      have hcoe (z : OnePoint K) (hz : z ≠ (p : OnePoint K)) : ∃ c : K, g • z = (c : OnePoint K) :=
        by cases hgz : g • z with
        | infty => exact (hz (by rw [← hgp, ← hgz, inv_smul_smul])).elim
        | coe c => exact ⟨c, rfl⟩
      obtain ⟨a, ha⟩ := hcoe x hx; obtain ⟨b, hb⟩ := hcoe y hy
      obtain ⟨_, ⟨h, hh, rfl⟩, hab⟩ := h1tr a b
      have hstep : (g * h * g⁻¹) • (g • x) = g • y := by rw [ha, hb]; exact hab
      exact ⟨h, hh, by simpa [inv_smul_smul] using conj_smul_iff.1 hstep⟩
  · let g : GL (Fin 2) K := (upperRightHom p * TauCeti.GL2WeylElement K)⁻¹
    have hgp : g • (p : OnePoint K) = OnePoint.infty := by
      rw [← show (upperRightHom p * TauCeti.GL2WeylElement K) • (OnePoint.infty : OnePoint K) = p
        by rw [mul_smul, gl2Weyl_smul_infty, upperRightHom_smul_coe, zero_add], inv_smul_smul]
    obtain ⟨⟨g', hU, hB⟩, _⟩ := (hasGL2RootType_complexStable_iff_orbit
      (H.map (MulAut.conj g).toMonoidHom)).2 ⟨by
        rintro _ ⟨h, hh, rfl⟩; rw [TauCeti.GL2Borel.mem_iff, ← OnePoint.smul_infty_eq_self_iff,
          ← hgp]; exact conj_smul_iff.2 (by rw [inv_smul_smul, hpfix h hh]), fun x y ↦ by
        have hne (z : K) : g⁻¹ • (z : OnePoint K) ≠ (p : OnePoint K) := fun h ↦
          OnePoint.infty_ne_coe z (by simpa [hgp] using (congrArg (g • ·) h).symm)
        obtain ⟨h, hh, hxy⟩ := hptr _ _ (hne x) (hne y)
        exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, conj_smul_iff.2 hxy⟩⟩
    rw [← map_conj_sup_center, map_conj_comp] at hU hB; refine ⟨⟨g' * g, hU, hB⟩, fun hHB ↦ ?_⟩
    obtain ⟨h, hh, hinf⟩ := hptr OnePoint.infty ((p + 1 : K) : OnePoint K) (by simp)
      (fun h ↦ one_ne_zero (by linear_combination OnePoint.coe_eq_coe.1 h))
    rw [OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (hHB hh))] at hinf
    exact OnePoint.infty_ne_coe _ hinf

/-- $\mathbb{P}^1$-orbit characterization of **noncompact imaginary** roots over an infinite field:
$H$ fixes $\infty$ and a finite point $p \in K$, and acts transitively on $K \setminus \{p\}$. -/
theorem hasGL2RootType_noncompactImaginary_iff_orbit [Infinite K] [DecidableEq K]
    (H : Subgroup (GL (Fin 2) K)) : HasGL2RootType H .noncompactImaginary ↔
      H ≤ TauCeti.GL2Borel K ∧ ∃ p : K, (∀ h ∈ H, h • (p : OnePoint K) = (p : OnePoint K)) ∧
        ∀ x y : K, x ≠ p → y ≠ p → ∃ h ∈ H, h • (x : OnePoint K) = (y : OnePoint K) := by
  refine ⟨fun ⟨⟨g, hT, hN⟩, hHB⟩ ↦ ⟨hHB, ?_⟩, fun ⟨hHB, p, hpfix, hptr⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have hgi : ∃ g₁ : GL (Fin 2) K, g₁ • (OnePoint.infty : OnePoint K) = OnePoint.infty ∧
        gl2DiagTorus K ≤ (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g₁).toMonoidHom ∧
        (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g₁).toMonoidHom ≤
          gl2DiagTorusNormalizer K := by
      cases hgx : g • (OnePoint.infty : OnePoint K) with
      | infty => exact ⟨g, hgx, hT, hN⟩
      | coe t =>
        let d : GL (Fin 2) K := TauCeti.diagGL ![Units.mk0 c hc.1, 1]
        obtain ⟨u, hu, hgu⟩ := Subgroup.mem_map.1
          (hT ((mem_gl2DiagTorus_iff_exists (g := d)).2 ⟨_, rfl⟩))
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgu
        have hdt : d • (t : OnePoint K) = (t : OnePoint K) := by
          rw [← hgx, ← hgu, ← mul_smul, show g * u * g⁻¹ * g = g * u by group, mul_smul,
            OnePoint.smul_infty_eq_self_iff.2
              (TauCeti.GL2Borel.mem_iff.1 (sup_le hHB center_le_gl2Borel hu))]
        rw [OnePoint.smul_some_eq_ite] at hdt
        have ht0 : t = 0 := (mul_eq_zero.1 (by
          linear_combination (by simpa [d] using hdt : c * t = t) : (c - 1) * t = 0)).resolve_left
            (sub_ne_zero.2 hc.2)
        let w := TauCeti.GL2WeylElement K; have hw2 := TauCeti.gl2WeylElement_mul_self K
        have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw2
        have hwN : w ∈ gl2DiagTorusNormalizer K :=
          Subgroup.mem_sup_right (Subgroup.subset_closure rfl)
        refine ⟨w * g, by rw [mul_smul, hgx, ht0, gl2Weyl_smul_zero], fun x hx ↦ ?_, ?_⟩
        · rw [← map_conj_comp]; exact Subgroup.mem_map.2 ⟨w * x * w⁻¹,
            hT (by rw [hw_inv]; exact weyl_conj_mem_gl2DiagTorus hx),
            by change w * (w * x * w⁻¹) * w⁻¹ = x
               simp only [hw_inv, mul_assoc]; rw [hw2, mul_one, ← mul_assoc, hw2, one_mul]⟩
        · rw [← map_conj_comp]; rintro _ ⟨x, hx, rfl⟩
          exact mul_mem (mul_mem hwN (hN hx)) (inv_mem hwN)
    obtain ⟨g₁, hg₁, hT₁, hN₁⟩ := hgi
    obtain ⟨hne, hstab, htr⟩ := gl2DiagTorusNormalizer_orbit_of_conj hT₁ hN₁
    have hinf : g₁⁻¹ • (OnePoint.infty : OnePoint K) = OnePoint.infty :=
      by simpa using congrArg (g₁⁻¹ • ·) hg₁.symm
    cases hp : g₁⁻¹ • ((0 : K) : OnePoint K) with
    | infty => exact (hne (hinf.trans hp.symm)).elim
    | coe p =>
      refine ⟨p, fun h hh ↦ (hinf ▸ hp ▸ (hstab h hh).2).resolve_left fun h0 ↦
          OnePoint.infty_ne_coe p (smul_left_cancel h ((OnePoint.smul_infty_eq_self_iff.2
            (TauCeti.GL2Borel.mem_iff.1 (hHB hh))).trans h0.symm)), fun x y hx hy ↦ ?_⟩
      obtain ⟨h, hh, -, -, hxy⟩ := htr (x : OnePoint K) (y : OnePoint K) (by rw [hinf]; simp)
        (by rw [hp]; exact fun h ↦ hx (OnePoint.coe_eq_coe.1 h)) (by rw [hinf]; simp)
        (by rw [hp]; exact fun h ↦ hy (OnePoint.coe_eq_coe.1 h)); exact ⟨h, hh, hxy⟩
  · have heq := gl2DiagTorus_eq_of_fix_infty_and_point hHB hpfix hptr
    rw [← map_conj_sup_center] at heq
    exact ⟨⟨upperRightHom (-p), heq.symm.le, heq.le.trans le_sup_left⟩, hHB⟩

/-- $\mathbb{P}^1$-orbit characterization of **real** roots: $H$ does not fix $\infty$, stabilizes
a pair $\{p_1, p_2\}$, and its pointwise stabilizer acts transitively off $\{p_1, p_2\}$. -/
theorem hasGL2RootType_real_iff_orbit [DecidableEq K] (H : Subgroup (GL (Fin 2) K)) :
    HasGL2RootType H .real ↔ ¬ H ≤ TauCeti.GL2Borel K ∧ ∃ p₁ p₂ : OnePoint K, p₁ ≠ p₂ ∧
        (∀ h ∈ H, h • p₁ ∈ ({p₁, p₂} : Set (OnePoint K)) ∧
          h • p₂ ∈ ({p₁, p₂} : Set (OnePoint K))) ∧
        ∀ x y : OnePoint K, x ≠ p₁ → x ≠ p₂ → y ≠ p₁ → y ≠ p₂ →
          ∃ h ∈ H, h • p₁ = p₁ ∧ h • p₂ = p₂ ∧ h • x = y := by
  refine ⟨fun ⟨⟨g, hT, hN⟩, hnB⟩ ↦ ⟨hnB, g⁻¹ • OnePoint.infty, g⁻¹ • ((0 : K) : OnePoint K),
      gl2DiagTorusNormalizer_orbit_of_conj hT hN⟩, fun ⟨hnB, p₁, p₂, hne, hstab, htr⟩ ↦ ?_⟩
  obtain ⟨g, hgp₁, hgp₂⟩ := exists_gl2_smul_pair hne; refine ⟨⟨g, ?_, ?_⟩, hnB⟩
  · rw [map_conj_sup_center]; refine gl2DiagTorus_le_sup_center_of_trans fun u ↦ ?_
    have hne1 (z : K) : g⁻¹ • (z : OnePoint K) ≠ p₁ := fun h ↦
      OnePoint.infty_ne_coe z (by simpa [hgp₁] using (congrArg (g • ·) h).symm)
    have hne2 {z : K} (hz : z ≠ 0) : g⁻¹ • (z : OnePoint K) ≠ p₂ := fun h ↦
      hz (OnePoint.coe_eq_coe.1 (by simpa [hgp₂] using congrArg (g • ·) h))
    obtain ⟨h, hh, hp₁, hp₂, hxy⟩ := htr _ _ (hne1 1) (hne2 one_ne_zero) (hne1 u) (hne2 u.ne_zero)
    exact ⟨g * h * g⁻¹, ⟨h, hh, rfl⟩, mem_gl2DiagTorus_iff_fix_infty_zero.2
      ⟨conj_smul_iff.2 (by rw [← hgp₁, inv_smul_smul, hp₁]),
       conj_smul_iff.2 (by rw [← hgp₂, inv_smul_smul, hp₂])⟩, conj_smul_iff.2 hxy⟩
  · rw [map_conj_sup_center]; refine sup_le ?_ (le_trans center_le_gl2DiagTorus le_sup_left)
    rintro _ ⟨h, hh, rfl⟩; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine mem_gl2DiagTorusNormalizer_iff_stab.2
      ⟨(hstab h hh).1.imp (fun h1 ↦ conj_smul_iff.2 (by rw [← hgp₁, inv_smul_smul, h1]))
        (fun h1 ↦ conj_smul_iff.2 (by simp only [← hgp₁, ← hgp₂, inv_smul_smul]; exact h1)),
       (hstab h hh).2.imp
        (fun h2 ↦ conj_smul_iff.2 (by simp only [← hgp₂, ← hgp₁, inv_smul_smul]; exact h2))
        (fun h2 ↦ conj_smul_iff.2 (by rw [← hgp₂, inv_smul_smul, h2]))⟩

/-- Over an infinite field, the five root types in `RootType` are pairwise mutually exclusive. -/
theorem hasGL2RootType_disjoint [Infinite K] {H : Subgroup (GL (Fin 2) K)} {t₁ t₂ : RootType}
    (h₁ : HasGL2RootType H t₁) (h₂ : HasGL2RootType H t₂) : t₁ = t₂ := by
  classical
  have htop_le (C : Subgroup (GL (Fin 2) K)) (hC : C ≠ ⊤)
      (htop : H ⊔ Subgroup.center (GL (Fin 2) K) = ⊤) (g : GL (Fin 2) K)
      (hle : (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g).toMonoidHom ≤ C) : False :=
    hC <| eq_top_iff.2 fun x _ ↦ hle <| Subgroup.mem_map.2
      ⟨g⁻¹ * x * g, htop.symm ▸ Subgroup.mem_top _, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  have hN_ne_top : gl2DiagTorusNormalizer K ≠ ⊤ := fun h ↦ by
    rcases mem_gl2DiagTorusNormalizer_iff.1 (h ▸ Subgroup.mem_top (upperRightHom (1 : K))) with
      ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hcs_nci : HasGL2RootType H .complexStable → HasGL2RootType H .noncompactImaginary →
      False := fun hcs hnci ↦ by
    obtain ⟨_, htr⟩ := (hasGL2RootType_complexStable_iff_orbit H).1 hcs
    obtain ⟨_, p, hpfix, _⟩ := (hasGL2RootType_noncompactImaginary_iff_orbit H).1 hnci
    obtain ⟨h, hh, h1⟩ := htr p (p + 1); rw [hpfix h hh] at h1
    exact one_ne_zero (by linear_combination -(OnePoint.coe_eq_coe.1 h1))
  have hcu_real : HasGL2RootType H .complexUnstable → HasGL2RootType H .real → False :=
    fun hcu hr ↦ by
      obtain ⟨p, _, hptr⟩ := (hasGL2RootType_complexUnstable_iff_orbit H).1 hcu
      obtain ⟨_, p₁, p₂, hne, hstab, _⟩ := (hasGL2RootType_real_iff_orbit H).1 hr
      obtain ⟨r, hr⟩ := @Infinite.exists_notMem_finset (OnePoint K)
        (Infinite.of_injective OnePoint.some fun _ _ ↦ OnePoint.coe_eq_coe.1)
        ({(p : OnePoint K), p₁, p₂} : Finset (OnePoint K))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      by_cases h1 : p₁ = (p : OnePoint K)
      · obtain ⟨h, hh, hqr⟩ := hptr p₂ r (fun h2 ↦ hne (h1.trans h2.symm)) hr.1
        exact (hstab h hh).2.elim (hr.2.1 <| hqr.symm.trans ·) (hr.2.2 <| hqr.symm.trans ·)
      · obtain ⟨h, hh, hqr⟩ := hptr p₁ r h1 hr.1
        exact (hstab h hh).1.elim (hr.2.1 <| hqr.symm.trans ·) (hr.2.2 <| hqr.symm.trans ·)
  have hnot_ci {t : RootType} (ht : t ≠ .compactImaginary) (ht' : HasGL2RootType H t)
      (hci : HasGL2RootType H .compactImaginary) : False := by
    cases t <;> try exact ht rfl
    · obtain ⟨g, _, hB⟩ := ht'.1; exact htop_le _ (TauCeti.GL2Borel.ne_top K) hci g hB
    · obtain ⟨g, _, hB⟩ := ht'.1; exact htop_le _ (TauCeti.GL2Borel.ne_top K) hci g hB
    · obtain ⟨g, _, hN⟩ := ht'.1; exact htop_le _ hN_ne_top hci g hN
    · obtain ⟨g, _, hN⟩ := ht'.1; exact htop_le _ hN_ne_top hci g hN
  cases t₁ <;> cases t₂ <;> first
    | rfl
    | exact (hnot_ci (by decide) h₁ h₂).elim
    | exact (hnot_ci (by decide) h₂ h₁).elim
    | exact (hcs_nci h₁ h₂).elim
    | exact (hcs_nci h₂ h₁).elim
    | exact (hcu_real h₁ h₂).elim
    | exact (hcu_real h₂ h₁).elim
    | exact (h₂.2 h₁.2).elim
    | exact (h₁.2 h₂.2).elim

end GL2SubgroupsAndRootType

end Papers.arxiv_2502_10912
