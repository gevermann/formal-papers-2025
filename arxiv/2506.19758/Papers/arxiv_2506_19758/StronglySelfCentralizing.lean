module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Towers, Ismael Gutierrez, Luis
   Fernandez, "The nilpotent graph of a finite-dimensional Lie algebra", arXiv:2506.19758,
   https://arxiv.org/abs/2506.19758v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Papers.arxiv_2506_19758.NilpotentGraph

import PaperLib.Algebra.Lie.Sl2Abelian

/-!
# Strongly Self-Centralizing Subalgebras and Clique Number Bounds

This module formalizes Section 6 of *The nilpotent graph of a finite-dimensional Lie algebra*:
strongly self-centralizing Lie subalgebras, concrete examples (the $2$-dimensional affine Lie
algebra, the $3$-dimensional dilated-plane Lie algebra, and the sharp rank-$1$ odd-characteristic
diagonal Cartan subalgebra of $\mathfrak{sl}_2$), clique-number bounds from nilpotent ideals and the
nilradical, and the structural consequences of admitting a proper nonzero strongly self-centralizing
subalgebra.

## Main declarations

* `Papers.arxiv_2506_19758.DilatedPlane`,
  `Papers.arxiv_2506_19758.DilatedPlane.planeSubalgebra`,
  `Papers.arxiv_2506_19758.DilatedPlane.isStronglySelfCentralizing_planeSubalgebra`: Example 6.2 —
  the $3$-dimensional Lie algebra with basis $\{e, f, g\}$, $[e, f] = 0$, $[e, g] = e$,
  $[f, g] = f$, and its $2$-dimensional strongly self-centralizing subalgebra $U = Fe + Ff$.
* `Papers.arxiv_2506_19758.isStronglySelfCentralizing_diagonalCartan_fin_two`: sharp repair of
  Example 6.3 — for $n = 2$ and $(2 : K) \ne 0$, the diagonal Cartan subalgebra of
  $\mathfrak{sl}_2(K)$ is strongly self-centralizing.
* `Papers.arxiv_2506_19758.ncard_sdiff_nilpotentizer_le_cliqueNum_of_isNilpotent`,
  `Papers.arxiv_2506_19758.ncard_nilradical_sdiff_nilpotentizer_le_cliqueNum`: Lemma 6.4 — every
  nilpotent subalgebra/ideal $N$ of a finite Lie algebra $L$ satisfies
  $|N \setminus (N \cap \mathrm{nil}(L))| \le \omega(\Gamma_{\mathfrak{N}}(L))$.
* `Papers.arxiv_2506_19758.not_connected_nilpotentGraph_of_isStronglySelfCentralizing`,
  `Papers.arxiv_2506_19758.card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing`:
  Theorem 6.5 (parts (2) and (3), complementing
  `LieSubalgebra.nilpotentizerAt_eq_of_isStronglySelfCentralizing` for part (1)) — a proper nonzero
  strongly self-centralizing subalgebra forces $\Gamma_{\mathfrak{N}}(L)$ to be disconnected and
  $|N(L)| - 1 \le \omega(\Gamma_{\mathfrak{N}}(L))$ for finite $L$ in arbitrary characteristic.
* `Papers.arxiv_2506_19758.witness_stronglySelfCentralizing_dilatedPlane`,
  `Papers.arxiv_2506_19758.witness_stronglySelfCentralizing_sl_fin_two`: joint intended-domain
  witnesses of Theorem 6.5 on `DilatedPlane (ZMod 2)` and `sl (Fin 2) (ZMod 3)`.

## Source correspondence

From David Towers, Ismael Gutierrez, and Luis Fernandez,
*The nilpotent graph of a finite-dimensional Lie algebra* (`arXiv:2506.19758v1`):
* Section 6 (Definition 6.1): `LieSubalgebra.IsStronglySelfCentralizing`
  (`PaperLib.Algebra.Lie.Nilpotentizer`).
* Section 6 (Example 6.1): `LieAlgebra.AffineLine.isStronglySelfCentralizing_dilationSpan`
  (`PaperLib.Algebra.Lie.Nilpotentizer`).
* Section 6 (Example 6.2): `DilatedPlane`, `DilatedPlane.planeSubalgebra`,
  `DilatedPlane.isStronglySelfCentralizing_planeSubalgebra`.
* Section 6 (Example 6.3, sharp $n = 2$ odd-characteristic repair):
  `isStronglySelfCentralizing_diagonalCartan_fin_two` (counterexample for $n \ge 3$ in
  `Papers.arxiv_2506_19758.Errata`).
* Section 6 (Lemma 6.4):
  `ncard_sdiff_nilpotentizer_le_cliqueNum_of_isNilpotent`,
  `ncard_nilradical_sdiff_nilpotentizer_le_cliqueNum`.
* Section 6 (Theorem 6.5):
  `LieSubalgebra.nilpotentizerAt_eq_of_isStronglySelfCentralizing`
  (`PaperLib.Algebra.Lie.Nilpotentizer`),
  `not_connected_nilpotentGraph_of_isStronglySelfCentralizing`,
  `card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing`,
  `witness_stronglySelfCentralizing_dilatedPlane`,
  `witness_stronglySelfCentralizing_sl_fin_two`.

## Formalization Notes

Example 6.3 holds for $n = 2$ with $p \nmid 2$, whereas for $n \ge 3$ with $p \nmid n$ the diagonal
subalgebra of $\mathfrak{sl}_n(\mathbb{F}_q)$ is not strongly self-centralizing (disproved in
`Papers.arxiv_2506_19758.Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2506_19758

open LieAlgebra

/-! ### 1. Example 6.2: the 3-dimensional dilated-plane Lie algebra -/

/-- The `3`-dimensional Lie algebra over `R` on basis `{e, f, g}` with brackets
`⁅e, f⁆ = 0`, `⁅e, g⁆ = e`, and `⁅f, g⁆ = f`. -/
@[ext]
structure DilatedPlane (R : Type*) where
  /-- Coordinate along `e`. -/
  ce : R
  /-- Coordinate along `f`. -/
  cf : R
  /-- Coordinate along the dilation generator `g`. -/
  cg : R

namespace DilatedPlane

section ModuleStructure

/-- Componentwise scalar multiplication on `DilatedPlane R`. -/
instance {S R : Type*} [SMul S R] : SMul S (DilatedPlane R) :=
  ⟨fun s x ↦ ⟨s • x.ce, s • x.cf, s • x.cg⟩⟩

@[simp, grind =] theorem smul_ce {S R : Type*} [SMul S R] (s : S) (x : DilatedPlane R) :
    (s • x).ce = s • x.ce := rfl
@[simp, grind =] theorem smul_cf {S R : Type*} [SMul S R] (s : S) (x : DilatedPlane R) :
    (s • x).cf = s • x.cf := rfl
@[simp, grind =] theorem smul_cg {S R : Type*} [SMul S R] (s : S) (x : DilatedPlane R) :
    (s • x).cg = s • x.cg := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `DilatedPlane R`. -/
instance : Zero (DilatedPlane R) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `DilatedPlane R`. -/
instance : Add (DilatedPlane R) := ⟨fun x y ↦ ⟨x.ce + y.ce, x.cf + y.cf, x.cg + y.cg⟩⟩
/-- Componentwise negation on `DilatedPlane R`. -/
instance : Neg (DilatedPlane R) := ⟨fun x ↦ ⟨-x.ce, -x.cf, -x.cg⟩⟩
/-- Componentwise subtraction on `DilatedPlane R`. -/
instance : Sub (DilatedPlane R) := ⟨fun x y ↦ ⟨x.ce - y.ce, x.cf - y.cf, x.cg - y.cg⟩⟩

@[simp, grind =] theorem zero_ce : (0 : DilatedPlane R).ce = 0 := rfl
@[simp, grind =] theorem zero_cf : (0 : DilatedPlane R).cf = 0 := rfl
@[simp, grind =] theorem zero_cg : (0 : DilatedPlane R).cg = 0 := rfl
@[simp, grind =] theorem add_ce (x y : DilatedPlane R) : (x + y).ce = x.ce + y.ce := rfl
@[simp, grind =] theorem add_cf (x y : DilatedPlane R) : (x + y).cf = x.cf + y.cf := rfl
@[simp, grind =] theorem add_cg (x y : DilatedPlane R) : (x + y).cg = x.cg + y.cg := rfl
@[simp, grind =] theorem neg_ce (x : DilatedPlane R) : (-x).ce = -x.ce := rfl
@[simp, grind =] theorem neg_cf (x : DilatedPlane R) : (-x).cf = -x.cf := rfl
@[simp, grind =] theorem neg_cg (x : DilatedPlane R) : (-x).cg = -x.cg := rfl
@[simp, grind =] theorem sub_ce (x y : DilatedPlane R) : (x - y).ce = x.ce - y.ce := rfl
@[simp, grind =] theorem sub_cf (x y : DilatedPlane R) : (x - y).cf = x.cf - y.cf := rfl
@[simp, grind =] theorem sub_cg (x y : DilatedPlane R) : (x - y).cg = x.cg - y.cg := rfl

/-- Componentwise additive commutative group structure on `DilatedPlane R`. -/
instance : AddCommGroup (DilatedPlane R) :=
  Function.Injective.addCommGroup (fun x : DilatedPlane R ↦ (x.ce, x.cf, x.cg))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `DilatedPlane R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (DilatedPlane R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- Lie bracket on `DilatedPlane R`: `[e, f] = 0`, `[e, g] = e`, `[f, g] = f`. -/
instance : Bracket (DilatedPlane R) (DilatedPlane R) where
  bracket x y := ⟨x.ce * y.cg - x.cg * y.ce, x.cf * y.cg - x.cg * y.cf, 0⟩

@[simp, grind =] theorem lie_ce (x y : DilatedPlane R) :
    ⁅x, y⁆.ce = x.ce * y.cg - x.cg * y.ce := rfl
@[simp, grind =] theorem lie_cf (x y : DilatedPlane R) :
    ⁅x, y⁆.cf = x.cf * y.cg - x.cg * y.cf := rfl
@[simp, grind =] theorem lie_cg (x y : DilatedPlane R) : ⁅x, y⁆.cg = 0 := rfl

/-- Lie ring structure on `DilatedPlane R`. -/
instance : LieRing (DilatedPlane R) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp [mul_comm]
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `DilatedPlane R`. -/
instance : LieAlgebra R (DilatedPlane R) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R)

/-- First basis vector `e = ⟨1, 0, 0⟩` of `DilatedPlane R`. -/
def e : DilatedPlane R := ⟨1, 0, 0⟩
/-- Second basis vector `f = ⟨0, 1, 0⟩` of `DilatedPlane R`. -/
def f : DilatedPlane R := ⟨0, 1, 0⟩
/-- Acting basis vector `g = ⟨0, 0, 1⟩` of `DilatedPlane R`. -/
def g : DilatedPlane R := ⟨0, 0, 1⟩

/-- Definitional expansion of `DilatedPlane.e`. -/
theorem e_def : e R = ⟨1, 0, 0⟩ := rfl
/-- Definitional expansion of `DilatedPlane.f`. -/
theorem f_def : f R = ⟨0, 1, 0⟩ := rfl
/-- Definitional expansion of `DilatedPlane.g`. -/
theorem g_def : g R = ⟨0, 0, 1⟩ := rfl

@[simp, grind =] theorem e_ce : (e R).ce = 1 := rfl
@[simp, grind =] theorem e_cf : (e R).cf = 0 := rfl
@[simp, grind =] theorem e_cg : (e R).cg = 0 := rfl
@[simp, grind =] theorem f_ce : (f R).ce = 0 := rfl
@[simp, grind =] theorem f_cf : (f R).cf = 1 := rfl
@[simp, grind =] theorem f_cg : (f R).cg = 0 := rfl
@[simp, grind =] theorem g_ce : (g R).ce = 0 := rfl
@[simp, grind =] theorem g_cf : (g R).cf = 0 := rfl
@[simp, grind =] theorem g_cg : (g R).cg = 1 := rfl

@[simp] theorem lie_e_f : ⁅e R, f R⁆ = 0 := by ext <;> simp [e, f]
@[simp] theorem lie_e_g : ⁅e R, g R⁆ = e R := by ext <;> simp [e, g]
@[simp] theorem lie_f_g : ⁅f R, g R⁆ = f R := by ext <;> simp [f, g]

/-- Coordinate `R`-linear equivalence `DilatedPlane R ≃ₗ[R] (Fin 3 → R)`. -/
def toFunLinearEquiv : DilatedPlane R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.ce, x.cf, x.cg]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp]
theorem toFunLinearEquiv_apply (x : DilatedPlane R) :
    toFunLinearEquiv R x = ![x.ce, x.cf, x.cg] :=
  rfl

@[simp]
theorem toFunLinearEquiv_symm_apply (v : Fin 3 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2⟩ :=
  rfl

/-- `DilatedPlane R` is a free `R`-module of rank `3`. -/
instance : Module.Free R (DilatedPlane R) :=
  Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `DilatedPlane R` is a finite `R`-module. -/
instance : Module.Finite R (DilatedPlane R) :=
  Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `DilatedPlane R` has rank `3` over any ring with the strong rank condition. -/
@[simp]
theorem finrank_eq_three [StrongRankCondition R] : Module.finrank R (DilatedPlane R) = 3 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- The `2`-dimensional abelian ideal `R ∙ e + R ∙ f` of `DilatedPlane R`. -/
def planeIdeal : LieIdeal R (DilatedPlane R) where
  carrier := {x | x.cg = 0}
  zero_mem' := rfl
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]
  lie_mem _ := rfl

/-- Definitional carrier expansion of `DilatedPlane.planeIdeal`. -/
theorem planeIdeal_def :
    (planeIdeal R : Set (DilatedPlane R)) = {x | x.cg = 0} :=
  rfl

@[simp, grind =]
theorem mem_planeIdeal_iff {x : DilatedPlane R} : x ∈ planeIdeal R ↔ x.cg = 0 :=
  Iff.rfl

/-- The `2`-dimensional Lie subalgebra `U = R e + R f` of `DilatedPlane R`. -/
def planeSubalgebra : LieSubalgebra R (DilatedPlane R) :=
  (planeIdeal R).toLieSubalgebra

/-- Definitional expansion of `DilatedPlane.planeSubalgebra`. -/
theorem planeSubalgebra_def :
    planeSubalgebra R = (planeIdeal R).toLieSubalgebra :=
  rfl

@[simp, grind =]
theorem mem_planeSubalgebra_iff {x : DilatedPlane R} : x ∈ planeSubalgebra R ↔ x.cg = 0 :=
  Iff.rfl

/-- `planeSubalgebra R` equals `Submodule.span R {e R, f R}`. -/
theorem planeSubalgebra_toSubmodule_eq_span :
    (planeSubalgebra R).toSubmodule = Submodule.span R ({e R, f R} : Set (DilatedPlane R)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hcg : x.cg = 0 := hx
    have hx_eq : x = x.ce • e R + x.cf • f R := by ext <;> simp [e, f, hcg]
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro y (rfl | rfl) <;> simp [e, f]

/-- `planeSubalgebra R` is a proper nonzero Lie subalgebra over any nontrivial ring `R`. -/
theorem planeSubalgebra_ne_bot_ne_top [Nontrivial R] :
    planeSubalgebra R ≠ ⊥ ∧ planeSubalgebra R ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have he : e R ∈ (⊥ : LieSubalgebra R (DilatedPlane R)) := by
      rw [← hbot, mem_planeSubalgebra_iff]; rfl
    rw [LieSubalgebra.mem_bot] at he
    exact one_ne_zero (congrArg ce he)
  · have hg : g R ∈ planeSubalgebra R := by rw [htop]; trivial
    rw [mem_planeSubalgebra_iff] at hg
    exact one_ne_zero hg

/-- Over any commutative domain `R`, `planeSubalgebra R` (`Re + Rf`) is a strongly
self-centralizing Lie subalgebra of `DilatedPlane R`. -/
theorem isStronglySelfCentralizing_planeSubalgebra [IsDomain R] :
    (planeSubalgebra R).IsStronglySelfCentralizing := by
  refine ⟨fun x hxU hx0 ↦ le_antisymm ?_ ?_⟩
  · intro y hy
    rw [mem_centralizerSubalgebra_iff] at hy
    rw [mem_planeSubalgebra_iff] at hxU ⊢
    have hce : x.ce * y.cg = 0 := by
      have h1 := congrArg ce hy
      simpa [hxU] using h1
    have hcf : x.cf * y.cg = 0 := by
      have h2 := congrArg cf hy
      simpa [hxU] using h2
    have hne : x.ce ≠ 0 ∨ x.cf ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hx0 (by ext <;> simp [hboth.1, hboth.2, hxU])
    rcases hne with h1 | h2
    · exact (mul_eq_zero.mp hce).resolve_left h1
    · exact (mul_eq_zero.mp hcf).resolve_left h2
  · intro y hyU
    rw [mem_centralizerSubalgebra_iff]
    rw [mem_planeSubalgebra_iff] at hxU hyU
    ext <;> simp [hxU, hyU]

/-- Over any field `K`, the nilradical of `DilatedPlane K` is `planeIdeal K` (`Ke + Kf`). -/
theorem nilradical_eq_planeIdeal (K : Type*) [Field K] :
    TauCeti.LieAlgebra.nilradical K (DilatedPlane K) = planeIdeal K := by
  have hpi_ab : IsLieAbelian (planeIdeal K) := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x.cg = 0 := hx
    have hy' : y.cg = 0 := hy
    exact Subtype.ext (by ext <;> simp [hx', hy'])
  have hpi_nil : LieRing.IsNilpotent (planeIdeal K) := inferInstance
  refine le_antisymm ?_ (LieIdeal.le_nilradical K (DilatedPlane K) (planeIdeal K) hpi_nil)
  rw [TauCeti.LieAlgebra.nilradical_le_iff]
  intro I hI x hxI
  by_contra hcg
  have h_ad : IsNilpotent (LieAlgebra.ad K (DilatedPlane K) x) :=
    LieIdeal.isNilpotent_ad_of_mem I hxI
  obtain ⟨k, hk⟩ := h_ad
  have hpow : ∀ m : ℕ, ((LieAlgebra.ad K (DilatedPlane K) x ^ m) (e K)).ce = (-x.cg) ^ m := by
    intro m
    induction m with
    | zero => simp [e]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      change ⁅x, (LieAlgebra.ad K (DilatedPlane K) x ^ m) (e K)⁆.ce = _
      rw [lie_ce]
      have hz_cg : ∀ n : ℕ, 0 < n → ((LieAlgebra.ad K (DilatedPlane K) x ^ n) (e K)).cg = 0 := by
        intro n hn
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
        rfl
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [e]
      · rw [hz_cg m (Nat.pos_of_ne_zero hm0), mul_zero, zero_sub, ih, pow_succ]
        ring
  have hk0 := congrArg ce (DFunLike.congr_fun hk (e K))
  rw [hpow k, LinearMap.zero_apply, zero_ce] at hk0
  exact pow_ne_zero k (neg_ne_zero.mpr hcg) hk0

end LieStructure

end DilatedPlane

/-! ### 2. Example 6.3 (sharp rank-1 case): diagonal Cartan of `sl(2, K)` -/

section SpecialLinear

open LieAlgebra.SpecialLinear

/-- Over any field `K` with `(2 : K) ≠ 0`, the diagonal Cartan subalgebra of `sl (Fin 2) K` is
strongly self-centralizing, nonzero, and proper. -/
theorem isStronglySelfCentralizing_diagonalCartan_fin_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (diagonalCartan (Fin 2) K).IsStronglySelfCentralizing ∧
      diagonalCartan (Fin 2) K ≠ ⊥ ∧ diagonalCartan (Fin 2) K ≠ ⊤ := by
  refine ⟨⟨fun x hx hx0 ↦ le_antisymm ?_ ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [mem_centralizerSubalgebra_iff] at hy
    have hsp : y ∈ Submodule.span K ({x} : Set (sl (Fin 2) K)) :=
      mem_span_singleton_of_lie_eq_zero h2 hx0 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hsp
    exact (diagonalCartan (Fin 2) K).smul_mem c hx
  · intro y hy
    rw [mem_centralizerSubalgebra_iff]
    exact lie_eq_zero_of_mem_diagonalCartan hx hy
  · intro hbot
    have hmem : singleSubSingle (0 : Fin 2) 1 (1 : K) ∈ (⊥ : LieSubalgebra K (sl (Fin 2) K)) := by
      rw [← hbot]
      exact singleSubSingle_mem_diagonalCartan 0 1 1
    rw [LieSubalgebra.mem_bot] at hmem
    exact TauCeti.singleSubSingle_ne_zero zero_ne_one (one_ne_zero (α := K)) hmem
  · intro htop
    have hmem : single (0 : Fin 2) 1 zero_ne_one (1 : K) ∈ diagonalCartan (Fin 2) K := by
      rw [htop]; trivial
    exact single_not_mem_diagonalCartan zero_ne_one (one_ne_zero (α := K)) hmem

end SpecialLinear

/-! ### 3. Lemma 6.4: clique-number bounds -/

section CliqueNumBounds

/-- In a finite `R`-Lie algebra `L` over any commutative ring `R`, for any nilpotent subalgebra
`U`, the set `U \ (U ∩ nil(L))` has cardinality at most `cliqueNum (nilpotentGraph R L)`. -/
theorem ncard_sdiff_nilpotentizer_le_cliqueNum_of_isNilpotent {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Finite L] (U : LieSubalgebra R L) [LieRing.IsNilpotent U] :
    ((U : Set L) \ ((U : Set L) ∩ nilpotentizer R L)).ncard ≤
      (nilpotentGraph R L).cliqueNum := by
  classical
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype {x : L // x ∉ nilpotentizer R L} := Fintype.ofFinite _
  let s : Set {x : L // x ∉ nilpotentizer R L} := {v | v.1 ∈ U}
  have _ : Fintype s := Fintype.ofFinite s
  let t : Finset {x : L // x ∉ nilpotentizer R L} := s.toFinset
  have hcl : (nilpotentGraph R L).IsClique (t : Set {x : L // x ∉ nilpotentizer R L}) := by
    simpa [t, s] using (isClique_nilpotentGraph_of_isNilpotent (R := R) (L := L) U).1
  have hle : t.card ≤ (nilpotentGraph R L).cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum hcl
  have heq : ((U : Set L) \ ((U : Set L) ∩ nilpotentizer R L)).ncard = t.card := by
    have hset : (U : Set L) \ ((U : Set L) ∩ nilpotentizer R L) = Subtype.val '' s := by
      ext x
      simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_image, Subtype.exists,
        s, Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
      tauto
    rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset t]
    simp [t]
  omega

/-- In a finite `R`-Lie algebra `L` over any commutative ring `R`,
`|N(L) \ (N(L) ∩ nil(L))| ≤ ω(Γ_N(L))`. -/
theorem ncard_nilradical_sdiff_nilpotentizer_le_cliqueNum {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [Finite L] :
    ((TauCeti.LieAlgebra.nilradical R L : Set L) \
        ((TauCeti.LieAlgebra.nilradical R L : Set L) ∩ nilpotentizer R L)).ncard ≤
      (nilpotentGraph R L).cliqueNum := by
  have _ : LieRing.IsNilpotent (TauCeti.LieAlgebra.nilradical R L).toLieSubalgebra :=
    TauCeti.LieAlgebra.nilradicalIsNilpotent R L
  exact ncard_sdiff_nilpotentizer_le_cliqueNum_of_isNilpotent
    (TauCeti.LieAlgebra.nilradical R L).toLieSubalgebra

end CliqueNumBounds

/-! ### 4. Theorem 6.5 -/

section StronglySelfCentralizingConsequences

/-- If `L` admits a proper nonzero strongly self-centralizing Lie subalgebra `U`, then
`nilpotentGraph R L` is disconnected. -/
theorem not_connected_nilpotentGraph_of_isStronglySelfCentralizing {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (U : LieSubalgebra R L) [U.IsStronglySelfCentralizing]
    (hbot : U ≠ ⊥) (htop : U ≠ ⊤) :
    ¬ (nilpotentGraph R L).Connected := by
  classical
  have hnil0 : nilpotentizer R L = ({0} : Set L) :=
    LieSubalgebra.nilpotentizer_eq_bot_of_isStronglySelfCentralizing U hbot htop
  obtain ⟨x, hxU, hx0⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hbot (le_antisymm (fun z hz ↦ (LieSubalgebra.mem_bot _).mpr (h z hz)) bot_le)
  obtain ⟨y, hyU⟩ : ∃ y : L, y ∉ U := by
    by_contra h
    push Not at h
    exact htop (eq_top_iff.mpr fun z _ ↦ h z)
  have hx_not : x ∉ nilpotentizer R L := fun h ↦
    hx0 (Set.mem_singleton_iff.mp (hnil0 ▸ h))
  have hy_not : y ∉ nilpotentizer R L := fun h ↦
    hyU ((Set.mem_singleton_iff.mp (hnil0 ▸ h)).symm ▸ U.zero_mem)
  have hreach_mem : ∀ {u v : {z : L // z ∉ nilpotentizer R L}},
      (nilpotentGraph R L).Reachable u v → u.1 ∈ U → v.1 ∈ U := by
    intro u v ⟨p⟩ huU
    induction p with
    | nil => exact huU
    | @cons a b c hab _ ih =>
      apply ih
      have ha0 : a.1 ≠ 0 := fun h0 ↦ a.2 (h0 ▸ zero_mem_nilpotentizer)
      rw [nilpotentGraph_adj_iff_mem_nilpotentizerAt,
        LieSubalgebra.nilpotentizerAt_eq_of_isStronglySelfCentralizing U huU ha0] at hab
      exact hab.2
  intro hconn
  exact hyU (hreach_mem (hconn ⟨x, hx_not⟩ ⟨y, hy_not⟩) hxU)

/-- In a finite `R`-Lie algebra `L` admitting a proper nonzero strongly self-centralizing
subalgebra `U`, `|N(L)| - 1 ≤ ω(Γ_N(L))`. -/
theorem card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing {R L : Type*}
    [CommRing R] [LieRing L] [LieAlgebra R L] [Finite L]
    (U : LieSubalgebra R L) [U.IsStronglySelfCentralizing] (hbot : U ≠ ⊥) (htop : U ≠ ⊤) :
    Nat.card (TauCeti.LieAlgebra.nilradical R L) - 1 ≤
      (nilpotentGraph R L).cliqueNum := by
  classical
  have hnil0 : nilpotentizer R L = ({0} : Set L) :=
    LieSubalgebra.nilpotentizer_eq_bot_of_isStronglySelfCentralizing U hbot htop
  have hle := ncard_nilradical_sdiff_nilpotentizer_le_cliqueNum (R := R) (L := L)
  have hset_eq : (TauCeti.LieAlgebra.nilradical R L : Set L) \
      ((TauCeti.LieAlgebra.nilradical R L : Set L) ∩ nilpotentizer R L) =
      (TauCeti.LieAlgebra.nilradical R L : Set L) \ {0} := by
    ext z
    simp [hnil0]
  rw [hset_eq] at hle
  have h0 : (0 : L) ∈ (TauCeti.LieAlgebra.nilradical R L : Set L) :=
    (TauCeti.LieAlgebra.nilradical R L).zero_mem
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0), Set.ncard_singleton,
    ← Nat.card_coe_set_eq] at hle
  exact hle

end StronglySelfCentralizingConsequences

/-! ### 5. Joint intended-domain witnesses for Theorem 6.5 -/

section Witnesses

/-- Joint intended-domain witness over `ZMod 2`: `DilatedPlane (ZMod 2)` is a `3`-dimensional Lie
algebra with proper nonzero strongly self-centralizing subalgebra `planeSubalgebra (ZMod 2)`,
disconnected nilpotent graph, and `|N(L)| - 1 = 3 ≤ ω(Γ_N(L))`. -/
theorem witness_stronglySelfCentralizing_dilatedPlane :
    let F := ZMod 2
    let L := DilatedPlane F
    let U := DilatedPlane.planeSubalgebra F
    U.IsStronglySelfCentralizing ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ¬ (nilpotentGraph F L).Connected ∧
      Nat.card (TauCeti.LieAlgebra.nilradical F L) - 1 = 3 ∧
      Nat.card (TauCeti.LieAlgebra.nilradical F L) - 1 ≤ (nilpotentGraph F L).cliqueNum := by
  let F := ZMod 2
  let L := DilatedPlane F
  let U := DilatedPlane.planeSubalgebra F
  have _ : Finite F := inferInstance
  have _ : Finite L := Finite.of_equiv _ (DilatedPlane.toFunLinearEquiv F).symm.toEquiv
  have hU : U.IsStronglySelfCentralizing :=
    DilatedPlane.isStronglySelfCentralizing_planeSubalgebra (R := F)
  have hne := DilatedPlane.planeSubalgebra_ne_bot_ne_top (R := F)
  have hdisc := @not_connected_nilpotentGraph_of_isStronglySelfCentralizing
    F L _ _ _ U hU hne.1 hne.2
  have hle := @card_nilradical_sub_one_le_cliqueNum_of_isStronglySelfCentralizing
    F L _ _ _ _ U hU hne.1 hne.2
  have hcard : Nat.card (TauCeti.LieAlgebra.nilradical F L) = 4 := by
    have hnil_eq : (TauCeti.LieAlgebra.nilradical F L : Set L) = (U : Set L) := by
      rw [DilatedPlane.nilradical_eq_planeIdeal]
      rfl
    have he : U ≃ₗ[F] (Fin 2 → F) :=
      { toFun := fun x ↦ ![x.1.ce, x.1.cf]
        invFun := fun v ↦ ⟨⟨v 0, v 1, 0⟩, rfl⟩
        left_inv := fun x ↦ Subtype.ext (by
          have hxcg : x.1.cg = 0 := x.2
          ext <;> simp [hxcg])
        right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    have hcard_eq : Nat.card (TauCeti.LieAlgebra.nilradical F L) = Nat.card U :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl L) fun z ↦ Set.ext_iff.mp hnil_eq z)
    rw [hcard_eq, Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card 2]
    norm_num
  exact ⟨hU, hne.1, hne.2, hdisc, by rw [hcard], hle⟩

/-- Joint intended-domain witness on `sl (Fin 2) (ZMod 3)`: the diagonal Cartan subalgebra is
proper, nonzero, and strongly self-centralizing, so `nilpotentGraph` is disconnected. -/
theorem witness_stronglySelfCentralizing_sl_fin_two :
    let F := ZMod 3
    let L := SpecialLinear.sl (Fin 2) F
    let U := SpecialLinear.diagonalCartan (Fin 2) F
    U.IsStronglySelfCentralizing ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧ ¬ (nilpotentGraph F L).Connected := by
  let F := ZMod 3
  let L := SpecialLinear.sl (Fin 2) F
  let U := SpecialLinear.diagonalCartan (Fin 2) F
  have h2 : (2 : F) ≠ 0 := by decide
  obtain ⟨hU, hbot, htop⟩ := isStronglySelfCentralizing_diagonalCartan_fin_two h2
  exact ⟨hU, hbot, htop,
    @not_connected_nilpotentGraph_of_isStronglySelfCentralizing
      F L _ _ _ U hU hbot htop⟩

end Witnesses

end Papers.arxiv_2506_19758
