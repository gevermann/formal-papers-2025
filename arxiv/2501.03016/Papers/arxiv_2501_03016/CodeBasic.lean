module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.RingEp
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Tactic.Ring

/-!
# Linear Codes over $E_p$, Generating Sets, and Residue/Torsion Decomposition

This module develops the foundational theory of left $E_p$-linear codes of length $n$:

- `EpCode`: left $E_p$-submodules of $\iota \to E_p$, equipped with `SetLike`,
  `CompleteLattice`, and forgetful $\mathbb{F}_p$-subspace `toZModSubmodule`.
- `epSpan`, `epSpanMatrix`, `fpSpan`, `IsGeneratingSet`, `IsGeneratorMatrix`, `liftMatrix`:
  left $E_p$-span, additive $\mathbb{F}_p$-span, generating sets, and generator matrices over $E_p$.
- `resCode`, `torCode`: the residue code $\mathrm{Res}(C)$ and torsion code $\mathrm{Tor}(C)$ over
  $\mathbb{F}_p$, together with the internal direct-sum decomposition
  $C = r \mathrm{Res}(C) \oplus t \mathrm{Tor}(C)$, `resProdTorEquiv`, and cardinality formula
  $|C| = p^{2m_1 + m_2}$.

## Source correspondence

- Section 2 (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 137–179): linear codes, generating sets, generator matrices, and residue and torsion codes.
- Section 3
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`, lines
  353–360):
  $r \mathrm{Res}(C) \subseteq C$ and $C = r \mathrm{Res}(C) \oplus t \mathrm{Tor}(C)$.
-/

public section

namespace Papers.arxiv_2501_03016

open TauCeti

/-- A left $E_p$-linear code of length $|\iota|$: a left $E_p$-submodule of $\iota \to E_p$. -/
@[ext]
structure EpCode (p : ℕ) (ι : Type*) where
  /-- Underlying set of codewords. -/
  carrier : Set (ι → Ep p)
  /-- Closure under zero. -/
  zero_mem' : 0 ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under negation. -/
  neg_mem' : ∀ {x}, x ∈ carrier → -x ∈ carrier
  /-- Closure under left multiplication by elements of $E_p$. -/
  smul_mem' : ∀ (e : Ep p) {x}, x ∈ carrier → (fun i ↦ e * x i) ∈ carrier

namespace EpCode

section Basic

variable {p : ℕ} {ι : Type*}

instance : SetLike (EpCode p ι) (ι → Ep p) where
  coe C := C.carrier
  coe_injective C D h := by cases C; cases D; congr

@[simp] theorem mem_mk {s : Set (ι → Ep p)} {h0 hadd hneg hsmul} {x : ι → Ep p} :
    x ∈ (⟨s, h0, hadd, hneg, hsmul⟩ : EpCode p ι) ↔ x ∈ s := Iff.rfl

@[simp] theorem zero_mem (C : EpCode p ι) : (0 : ι → Ep p) ∈ C := C.zero_mem'

theorem add_mem {C : EpCode p ι} {x y : ι → Ep p} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C :=
  C.add_mem' hx hy

theorem neg_mem {C : EpCode p ι} {x : ι → Ep p} (hx : x ∈ C) : -x ∈ C :=
  C.neg_mem' hx

theorem sub_mem {C : EpCode p ι} {x y : ι → Ep p} (hx : x ∈ C) (hy : y ∈ C) : x - y ∈ C := by
  rw [sub_eq_add_neg]
  exact add_mem hx (neg_mem hy)

theorem ep_smul_mem {C : EpCode p ι} (e : Ep p) {x : ι → Ep p} (hx : x ∈ C) :
    (fun i ↦ e * x i) ∈ C :=
  C.smul_mem' e hx

theorem nsmul_mem {C : EpCode p ι} (n : ℕ) {x : ι → Ep p} (hx : x ∈ C) : n • x ∈ C := by
  induction n with
  | zero => simp [zero_mem C]
  | succ n ih =>
    rw [succ_nsmul]
    exact add_mem ih hx

/-- Every left $E_p$-linear code is closed under scalar multiplication by $\mathbb{F}_p$. -/
theorem zmod_smul_mem [NeZero p] {C : EpCode p ι} (c : ZMod p) {x : ι → Ep p} (hx : x ∈ C) :
    c • x ∈ C := by
  have heq : c • x = c.val • x := by
    funext i
    simp only [Pi.smul_apply]
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul (ZMod p) c.val (x i)
  rw [heq]
  exact nsmul_mem c.val hx

/-- Forgetful $\mathbb{F}_p$-submodule associated with a left $E_p$-linear code. -/
def toZModSubmodule [NeZero p] (C : EpCode p ι) : Submodule (ZMod p) (ι → Ep p) where
  carrier := C.carrier
  zero_mem' := C.zero_mem'
  add_mem' := C.add_mem'
  smul_mem' c _ hx := zmod_smul_mem c hx

@[simp] theorem mem_toZModSubmodule [NeZero p] {C : EpCode p ι} {x : ι → Ep p} :
    x ∈ C.toZModSubmodule ↔ x ∈ C := Iff.rfl

/-- Construct a left $E_p$-linear code from an $\mathbb{F}_p$-submodule closed under left
multiplication by $E_p$. -/
def ofZModSubmodule (D : Submodule (ZMod p) (ι → Ep p))
    (hsmul : ∀ (e : Ep p) {x : ι → Ep p}, x ∈ D → (fun i ↦ e * x i) ∈ D) : EpCode p ι where
  carrier := D.carrier
  zero_mem' := D.zero_mem
  add_mem' := D.add_mem
  neg_mem' := D.neg_mem
  smul_mem' e {_} hx := hsmul e hx

@[simp] theorem mem_ofZModSubmodule {D : Submodule (ZMod p) (ι → Ep p)}
    {hsmul} {x : ι → Ep p} :
    x ∈ ofZModSubmodule D hsmul ↔ x ∈ D := Iff.rfl

end Basic

section Lattice

variable {p : ℕ} {ι : Type*}

instance : Bot (EpCode p ι) where
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      add_mem' := by rintro _ _ rfl rfl; simp
      neg_mem' := by rintro _ rfl; simp
      smul_mem' := by rintro e _ rfl; funext i; simp }

instance : Top (EpCode p ι) where
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      add_mem' := fun _ _ ↦ trivial
      neg_mem' := fun _ ↦ trivial
      smul_mem' := fun _ {_} _ ↦ trivial }

instance : Min (EpCode p ι) where
  min C D :=
    { carrier := C.carrier ∩ D.carrier
      zero_mem' := ⟨C.zero_mem, D.zero_mem⟩
      add_mem' := fun hx hy ↦ ⟨C.add_mem hx.1 hy.1, D.add_mem hx.2 hy.2⟩
      neg_mem' := fun hx ↦ ⟨C.neg_mem hx.1, D.neg_mem hx.2⟩
      smul_mem' := fun e {_} hx ↦ ⟨C.ep_smul_mem e hx.1, D.ep_smul_mem e hx.2⟩ }

instance : InfSet (EpCode p ι) where
  sInf S :=
    { carrier := ⋂ C ∈ S, (C : Set (ι → Ep p))
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_iInter] at hx hy ⊢
        intro C hC
        exact C.add_mem (hx C hC) (hy C hC)
      neg_mem' := fun hx ↦ by
        simp only [Set.mem_iInter] at hx ⊢
        intro C hC
        exact C.neg_mem (hx C hC)
      smul_mem' := fun e {_} hx ↦ by
        simp only [Set.mem_iInter] at hx ⊢
        intro C hC
        exact C.ep_smul_mem e (hx C hC) }

@[simp] theorem mem_bot {x : ι → Ep p} : x ∈ (⊥ : EpCode p ι) ↔ x = 0 := Iff.rfl
@[simp] theorem mem_top {x : ι → Ep p} : x ∈ (⊤ : EpCode p ι) := trivial
@[simp] theorem mem_inf {C D : EpCode p ι} {x : ι → Ep p} :
    x ∈ C ⊓ D ↔ x ∈ C ∧ x ∈ D := Iff.rfl
@[simp] theorem mem_sInf {S : Set (EpCode p ι)} {x : ι → Ep p} :
    x ∈ sInf S ↔ ∀ C ∈ S, x ∈ C := Set.mem_iInter₂

instance : Max (EpCode p ι) where
  max C D := sInf { E : EpCode p ι | (C : Set (ι → Ep p)) ⊆ E ∧ (D : Set (ι → Ep p)) ⊆ E }

instance : SupSet (EpCode p ι) where
  sSup S := sInf { E : EpCode p ι | ∀ C ∈ S, (C : Set (ι → Ep p)) ⊆ E }

instance : CompleteLattice (EpCode p ι) where
  le C D := (C : Set (ι → Ep p)) ⊆ (D : Set (ι → Ep p))
  lt C D :=
    (C : Set (ι → Ep p)) ⊆ (D : Set (ι → Ep p)) ∧ ¬ (D : Set (ι → Ep p)) ⊆ (C : Set (ι → Ep p))
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := SetLike.coe_injective (Set.Subset.antisymm h1 h2)
  bot := ⊥
  bot_le C := by rintro _ rfl; exact C.zero_mem
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sup := (· ⊔ ·)
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hE ↦ hE.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hE ↦ hE.2 hx
  sup_le _ _ _ h1 h2 _ hx := mem_sInf.mp hx _ ⟨h1, h2⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hC _ hx ↦ mem_sInf.mp hx _ hC, fun _ h _ hx ↦ mem_sInf.mpr fun C hC ↦ h hC hx⟩
  sSup := sSup
  isLUB_sSup _ :=
    ⟨fun _ hC _ hx ↦ mem_sInf.mpr fun _ hE ↦ hE _ hC hx, fun _ h _ hx ↦ mem_sInf.mp hx _ h⟩

theorem le_def {C D : EpCode p ι} : C ≤ D ↔ ∀ ⦃x⦄, x ∈ C → x ∈ D := Iff.rfl

theorem eq_bot_iff_forall {C : EpCode p ι} : C = ⊥ ↔ ∀ x ∈ C, x = 0 := by
  constructor
  · rintro rfl _ hx
    exact hx
  · intro h
    have hle : C ≤ ⊥ := fun x hx ↦ h x hx
    exact le_antisymm hle bot_le

end Lattice

section GeneratingSetsAndMatrices

variable {p : ℕ} {ι κ : Type*}

/-- Left $E_p$-span
$\langle X \rangle_{E_p} = \{ \sum_{j=1}^k e_j \boldsymbol{x}_j \mid
e_j \in E_p, \boldsymbol{x}_j \in X \}$,
which forms a left $E_p$-linear code. -/
def epSpan (X : Set (ι → Ep p)) : EpCode p ι where
  carrier := { y | ∃ (s : Finset (ι → Ep p)) (e : (ι → Ep p) → Ep p),
    (∀ x ∈ s, x ∈ X) ∧ y = ∑ x ∈ s, fun i ↦ e x * x i }
  zero_mem' := ⟨∅, fun _ ↦ 0, by simp, by simp⟩
  add_mem' := by
    classical
    rintro y₁ y₂ ⟨s₁, e₁, hs₁, rfl⟩ ⟨s₂, e₂, hs₂, rfl⟩
    refine ⟨s₁ ∪ s₂, fun x ↦ (if x ∈ s₁ then e₁ x else 0) + (if x ∈ s₂ then e₂ x else 0), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hs₁ x h1
      · exact hs₂ x h2
    · funext i
      simp only [Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [hx]
        · intro x _ hx
          simp [hx]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp [hx]
        · intro x _ hx
          simp [hx]
  neg_mem' := by
    rintro y ⟨s, e, hs, rfl⟩
    refine ⟨s, fun x ↦ -e x, hs, ?_⟩
    funext i
    simp [Finset.sum_apply]
  smul_mem' := by
    rintro a y ⟨s, e, hs, rfl⟩
    refine ⟨s, fun x ↦ a * e x, hs, ?_⟩
    funext i
    simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]

theorem mem_epSpan_iff {X : Set (ι → Ep p)} {y : ι → Ep p} :
    y ∈ epSpan X ↔ ∃ (s : Finset (ι → Ep p)) (e : (ι → Ep p) → Ep p),
      (∀ x ∈ s, x ∈ X) ∧ y = ∑ x ∈ s, fun i ↦ e x * x i := Iff.rfl

theorem epSpan_le_of_subset {X : Set (ι → Ep p)} {C : EpCode p ι} (hX : X ⊆ C) :
    epSpan X ≤ C := by
  classical
  rintro y ⟨s, e, hs, rfl⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact C.add_mem (C.ep_smul_mem (e x) (hX (hs x (Finset.mem_insert_self x s))))
      (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))

/-- Left $E_p$-span of the rows of a matrix $G \in M_{\kappa \times \iota}(E_p)$. -/
def epSpanMatrix [Fintype κ] (G : Matrix κ ι (Ep p)) : EpCode p ι where
  carrier := { y | ∃ c : κ → Ep p, y = ∑ k : κ, fun i ↦ c k * G k i }
  zero_mem' := ⟨0, by funext i; simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    funext i
    simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
  neg_mem' := by
    rintro y ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    funext i
    simp [Finset.sum_apply]
  smul_mem' := by
    rintro a y ⟨c, rfl⟩
    refine ⟨fun k ↦ a * c k, ?_⟩
    funext i
    simp [Finset.sum_apply, Finset.mul_sum, mul_assoc]

theorem mem_epSpanMatrix_iff [Fintype κ] {G : Matrix κ ι (Ep p)} {y : ι → Ep p} :
    y ∈ epSpanMatrix G ↔ ∃ c : κ → Ep p, y = ∑ k : κ, fun i ↦ c k * G k i := Iff.rfl

/-- The indexed row-span `epSpanMatrix G` coincides with `epSpan (Set.range G.row)`. -/
theorem epSpanMatrix_eq_epSpan [Fintype κ] (G : Matrix κ ι (Ep p)) :
    epSpanMatrix G = epSpan (Set.range G.row) := by
  classical
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Finset.univ.image G.row, fun x ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ G.row k = x), c k,
      ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · funext i
      simp only [Finset.sum_apply, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := G.row) (t := Finset.univ.image G.row)
        (fun k _ ↦ Finset.mem_image_of_mem G.row (Finset.mem_univ k))]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : G.row k = x := (Finset.mem_filter.mp hk).2
      rw [← hk']
      rfl
  · rintro ⟨s, f, hs, rfl⟩
    induction s using Finset.induction_on with
    | empty => exact zero_mem _
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      refine (epSpanMatrix G).add_mem ?_ (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))
      rcases hs x (Finset.mem_insert_self x s) with ⟨k, rfl⟩
      refine ⟨fun j ↦ if j = k then f (G.row k) else 0, ?_⟩
      funext i
      simp [Matrix.row_apply]

/-- Additive $\mathbb{F}_p$-span $\langle X \rangle_{\mathbb{F}_p}$ of a subset
$X \subseteq E_p^\iota$. -/
def fpSpan (X : Set (ι → Ep p)) : Submodule (ZMod p) (ι → Ep p) :=
  Submodule.span (ZMod p) X

theorem fpSpan_def (X : Set (ι → Ep p)) : fpSpan X = Submodule.span (ZMod p) X := by rfl

/-- A subset $X \subseteq C$ is a generating set of an $E_p$-linear code $C$ if
$\langle X \rangle_{E_p} \cup \langle X \rangle_{\mathbb{F}_p} = C$. -/
def IsGeneratingSet (C : EpCode p ι) (X : Set (ι → Ep p)) : Prop :=
  (epSpan X : Set (ι → Ep p)) ∪ (fpSpan X : Set (ι → Ep p)) = (C : Set (ι → Ep p))

/-- A matrix $G \in M_{\kappa \times \iota}(E_p)$ is a generator matrix of $C$ if its set of
rows is a generating set for $C$. -/
def IsGeneratorMatrix (C : EpCode p ι) (G : Matrix κ ι (Ep p)) : Prop :=
  IsGeneratingSet C (Set.range G.row)

/-- Lift $r G \in M_{\kappa \times \iota}(E_p)$ of a matrix
$G \in M_{\kappa \times \iota}(\mathbb{F}_p)$. -/
@[expose] def liftMatrix (p : ℕ) (G : Matrix κ ι (ZMod p)) : Matrix κ ι (Ep p) :=
  Matrix.of fun i j ↦ G i j • Ep.rEp p

@[simp] theorem liftMatrix_apply (G : Matrix κ ι (ZMod p)) (i : κ) (j : ι) :
    liftMatrix p G i j = G i j • Ep.rEp p := rfl

/-- For any matrix $G$ over $\mathbb{F}_p$, the $E_p$-span of $r G$ already contains the
$\mathbb{F}_p$-span of $r G$, so $r G$ is a generator matrix of `epSpanMatrix (liftMatrix p G)`. -/
theorem isGeneratorMatrix_liftMatrix [NeZero p] [Fintype κ] (G : Matrix κ ι (ZMod p)) :
    (epSpanMatrix (liftMatrix p G)).IsGeneratorMatrix (liftMatrix p G) := by
  classical
  unfold IsGeneratorMatrix IsGeneratingSet
  rw [← epSpanMatrix_eq_epSpan]
  ext y
  simp only [Set.mem_union, SetLike.mem_coe]
  refine ⟨fun h ↦ h.elim id fun hy ↦ ?_, Or.inl⟩
  have hle : fpSpan (Set.range (liftMatrix p G).row) ≤
      (epSpanMatrix (liftMatrix p G)).toZModSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨fun j ↦ if j = k then Ep.rEp p else 0, ?_⟩
    funext i
    simp [Matrix.row_apply]
  exact hle hy

/-- Any $E_p$-linear code having $r G$ as a generator matrix coincides with
$\langle r G \rangle_{E_p}$. -/
theorem eq_epSpanMatrix_liftMatrix_of_isGeneratorMatrix [NeZero p] [Fintype κ]
    {C : EpCode p ι} {G : Matrix κ ι (ZMod p)} (hCG : C.IsGeneratorMatrix (liftMatrix p G)) :
    C = epSpanMatrix (liftMatrix p G) := by
  have h1 : (epSpan (Set.range (liftMatrix p G).row) : Set (ι → Ep p)) ∪
      (fpSpan (Set.range (liftMatrix p G).row) : Set (ι → Ep p)) = (C : Set (ι → Ep p)) := hCG
  have h2 : (epSpan (Set.range (liftMatrix p G).row) : Set (ι → Ep p)) ∪
      (fpSpan (Set.range (liftMatrix p G).row) : Set (ι → Ep p)) =
      (epSpanMatrix (liftMatrix p G) : Set (ι → Ep p)) :=
    isGeneratorMatrix_liftMatrix G
  exact SetLike.coe_injective (h1.symm.trans h2)

/-- If every row of `G` belongs to `C` and the additive $\mathbb{F}_p$-span of its rows already
equals `C`, then `G` is a generator matrix of `C`. -/
theorem isGeneratorMatrix_of_fpSpan_eq {C : EpCode p ι} {G : Matrix κ ι (Ep p)}
    (hrow : ∀ k : κ, G.row k ∈ C)
    (hfp : (fpSpan (Set.range G.row) : Set (ι → Ep p)) = (C : Set (ι → Ep p))) :
    C.IsGeneratorMatrix G := by
  unfold IsGeneratorMatrix IsGeneratingSet
  have hep : (epSpan (Set.range G.row) : Set (ι → Ep p)) ⊆ (C : Set (ι → Ep p)) := by
    refine epSpan_le_of_subset ?_
    rintro _ ⟨k, rfl⟩
    exact hrow k
  rw [hfp, Set.union_eq_right.mpr hep]

/-- If every row of `G` belongs to `C` and every codeword in `C` is an $\mathbb{F}_p$-linear
combination of the rows of `G`, then `G` is a generator matrix of `C`. -/
theorem isGeneratorMatrix_of_zmod_sum [NeZero p] [Fintype κ] {C : EpCode p ι}
    {G : Matrix κ ι (Ep p)} (hrow : ∀ k : κ, G.row k ∈ C)
    (hsum : ∀ x ∈ C, ∃ c : κ → ZMod p, x = ∑ k : κ, c k • G.row k) :
    C.IsGeneratorMatrix G := by
  refine isGeneratorMatrix_of_fpSpan_eq hrow ?_
  apply Set.Subset.antisymm
  · intro x hx
    have hle : fpSpan (Set.range G.row) ≤ C.toZModSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hrow k)
    exact hle hx
  · intro x hx
    rcases hsum x hx with ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end GeneratingSetsAndMatrices

section ResidueAndTorsion

variable {p : ℕ} [NeZero p] {ι : Type*}

/-- Residue code $\mathrm{Res}(C) = \{ \alpha(\boldsymbol{x}) \mid \boldsymbol{x} \in C \}$
over $\mathbb{F}_p$. -/
def resCode (C : EpCode p ι) : LinearCode (ZMod p) ι where
  carrier := { u | ∃ x ∈ C, (fun i ↦ Ep.alpha p (x i)) = u }
  zero_mem' := ⟨0, C.zero_mem, by funext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, C.add_mem hx hy, by funext i; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, C.zmod_smul_mem c hx, by funext i; simp⟩

theorem mem_resCode_iff {C : EpCode p ι} {u : ι → ZMod p} :
    u ∈ resCode C ↔ ∃ x ∈ C, (fun i ↦ Ep.alpha p (x i)) = u := Iff.rfl

/-- Torsion code
$\mathrm{Tor}(C) = \{ \boldsymbol{v} \in \mathbb{F}_p^\iota \mid \boldsymbol{v} t \in C \}$
over $\mathbb{F}_p$. -/
def torCode (C : EpCode p ι) : LinearCode (ZMod p) ι where
  carrier := { v | (fun i ↦ v i • Ep.tEp p) ∈ C }
  zero_mem' := by
    change (fun i : ι ↦ (0 : ZMod p) • Ep.tEp p) ∈ C
    have h0 : (fun _ : ι ↦ (0 : ZMod p) • Ep.tEp p) = 0 := by funext i; simp
    rw [h0]
    exact C.zero_mem
  add_mem' := by
    intro u v hu hv
    change (fun i ↦ (u + v) i • Ep.tEp p) ∈ C
    have hadd : (fun i ↦ (u + v) i • Ep.tEp p) =
        (fun i ↦ u i • Ep.tEp p) + (fun i ↦ v i • Ep.tEp p) := by
      funext i; simp [add_smul]
    rw [hadd]
    exact C.add_mem hu hv
  smul_mem' := by
    intro c v hv
    change (fun i ↦ (c • v) i • Ep.tEp p) ∈ C
    have hsmul : (fun i ↦ (c • v) i • Ep.tEp p) = c • (fun i ↦ v i • Ep.tEp p) := by
      funext i; simp [mul_smul]
    rw [hsmul]
    exact C.zmod_smul_mem c hv

theorem mem_torCode_iff {C : EpCode p ι} {v : ι → ZMod p} :
    v ∈ torCode C ↔ (fun i ↦ v i • Ep.tEp p) ∈ C := Iff.rfl

/-- Inclusion $\mathrm{Res}(C) \subseteq \mathrm{Tor}(C)$ for every $E_p$-linear code $C$. -/
theorem resCode_le_torCode (C : EpCode p ι) : resCode C ≤ torCode C := by
  rintro u ⟨x, hx, rfl⟩
  rw [mem_torCode_iff]
  have htx : (fun i ↦ Ep.alpha p (x i) • Ep.tEp p) = (fun i ↦ Ep.tEp p * x i) := by
    funext i; simp
  rw [htx]
  exact C.ep_smul_mem (Ep.tEp p) hx

/-- Embedding $r D = \{ r \boldsymbol{u} \mid \boldsymbol{u} \in D \}$ as an
$\mathbb{F}_p$-subspace of $E_p^\iota$. -/
def rSubmodule (D : LinearCode (ZMod p) ι) : Submodule (ZMod p) (ι → Ep p) where
  carrier := { x | ∃ u ∈ D, (fun i ↦ u i • Ep.rEp p) = x }
  zero_mem' := ⟨0, D.zero_mem, by funext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, D.add_mem hu hv, by funext i; simp [add_smul]⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    exact ⟨c • u, D.smul_mem c hu, by funext i; simp [mul_smul]⟩

omit [NeZero p] in
theorem mem_rSubmodule_iff {D : LinearCode (ZMod p) ι} {x : ι → Ep p} :
    x ∈ rSubmodule D ↔ ∃ u ∈ D, (fun i ↦ u i • Ep.rEp p) = x := Iff.rfl

/-- Embedding $t D = \{ t \boldsymbol{v} \mid \boldsymbol{v} \in D \}$ as an
$\mathbb{F}_p$-subspace of $E_p^\iota$. -/
def tSubmodule (D : LinearCode (ZMod p) ι) : Submodule (ZMod p) (ι → Ep p) where
  carrier := { x | ∃ v ∈ D, (fun i ↦ v i • Ep.tEp p) = x }
  zero_mem' := ⟨0, D.zero_mem, by funext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, D.add_mem hu hv, by funext i; simp [add_smul]⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    exact ⟨c • v, D.smul_mem c hv, by funext i; simp [mul_smul]⟩

omit [NeZero p] in
theorem mem_tSubmodule_iff {D : LinearCode (ZMod p) ι} {x : ι → Ep p} :
    x ∈ tSubmodule D ↔ ∃ v ∈ D, (fun i ↦ v i • Ep.tEp p) = x := Iff.rfl

/-- Theorem `thm5` of the paper: $r \mathrm{Res}(C) \subseteq C$ for every $E_p$-linear code $C$. -/
theorem rSubmodule_resCode_le (C : EpCode p ι) : rSubmodule (resCode C) ≤ C.toZModSubmodule := by
  rintro _ ⟨u, ⟨x, hx, rfl⟩, rfl⟩
  rw [mem_toZModSubmodule]
  have hrx : (fun i ↦ Ep.alpha p (x i) • Ep.rEp p) = (fun i ↦ Ep.rEp p * x i) := by
    funext i
    simp [Ep.mul_eq_alpha_smul]
  rw [hrx]
  exact C.ep_smul_mem (Ep.rEp p) hx

theorem tSubmodule_torCode_le (C : EpCode p ι) : tSubmodule (torCode C) ≤ C.toZModSubmodule := by
  rintro _ ⟨v, hv, rfl⟩
  exact hv

/-- Disjointness of $r D_1$ and $t D_2$ inside $E_p^\iota$. -/
theorem disjoint_rSubmodule_tSubmodule (D₁ D₂ : LinearCode (ZMod p) ι) :
    Disjoint (rSubmodule D₁) (tSubmodule D₂) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨u, _, rfl⟩ ⟨v, _, hv⟩
  funext i
  have hi := congrFun hv i
  have h0 : u i • Ep.rEp p + (0 : ZMod p) • Ep.tEp p =
      (0 : ZMod p) • Ep.rEp p + v i • Ep.tEp p := by
    simpa using hi.symm
  have hu0 : u i = 0 := (Ep.tAdic_unique h0).1
  simp [hu0]

/-- Theorem `thm7` of the paper: every $E_p$-linear code decomposes as the internal direct sum
$C = r \mathrm{Res}(C) \oplus t \mathrm{Tor}(C)$. -/
theorem toZModSubmodule_eq_sup (C : EpCode p ι) :
    C.toZModSubmodule = rSubmodule (resCode C) ⊔ tSubmodule (torCode C) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_sup]
    refine ⟨fun i ↦ Ep.alpha p (x i) • Ep.rEp p,
      ⟨fun i ↦ Ep.alpha p (x i), ⟨x, hx, rfl⟩, rfl⟩,
      fun i ↦ Ep.beta p (x i) • Ep.tEp p,
      ⟨fun i ↦ Ep.beta p (x i), ?_, rfl⟩, ?_⟩
    · rw [mem_torCode_iff]
      have hsub : (fun i ↦ Ep.beta p (x i) • Ep.tEp p) =
          x - (fun i ↦ Ep.alpha p (x i) • Ep.rEp p) := by
        funext i
        simp only [Pi.sub_apply]
        conv_rhs => rw [Ep.tAdic_decomp (x i)]
        simp
      rw [hsub]
      exact C.sub_mem hx (rSubmodule_resCode_le C ⟨fun i ↦ Ep.alpha p (x i), ⟨x, hx, rfl⟩, rfl⟩)
    · funext i
      exact (Ep.tAdic_decomp (x i)).symm
  · exact sup_le (rSubmodule_resCode_le C) (tSubmodule_torCode_le C)

/-- Elementwise $t$-adic characterization of membership in $C$: $\boldsymbol{x} \in C$ if and
only if $\alpha(\boldsymbol{x}) \in \mathrm{Res}(C)$ and
$\beta(\boldsymbol{x}) \in \mathrm{Tor}(C)$. -/
theorem mem_iff_alpha_beta (C : EpCode p ι) (x : ι → Ep p) :
    x ∈ C ↔ (fun i ↦ Ep.alpha p (x i)) ∈ resCode C ∧ (fun i ↦ Ep.beta p (x i)) ∈ torCode C := by
  constructor
  · intro hx
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [mem_torCode_iff]
    have hsub : (fun i ↦ Ep.beta p (x i) • Ep.tEp p) =
        x - (fun i ↦ Ep.alpha p (x i) • Ep.rEp p) := by
      funext i
      simp only [Pi.sub_apply]
      conv_rhs => rw [Ep.tAdic_decomp (x i)]
      simp
    rw [hsub]
    exact C.sub_mem hx (rSubmodule_resCode_le C ⟨fun i ↦ Ep.alpha p (x i), ⟨x, hx, rfl⟩, rfl⟩)
  · rintro ⟨hu, hv⟩
    have hx : x = (fun i ↦ Ep.alpha p (x i) • Ep.rEp p) + (fun i ↦ Ep.beta p (x i) • Ep.tEp p) := by
      funext i
      exact Ep.tAdic_decomp (x i)
    rw [hx]
    exact C.add_mem (rSubmodule_resCode_le C ⟨_, hu, rfl⟩) hv

/-- Construct an $E_p$-linear code $r D_1 \oplus t D_2$ from any nested pair $D_1 \le D_2$ of
$\mathbb{F}_p$-linear codes. -/
def ofResTor (D₁ D₂ : LinearCode (ZMod p) ι) (h : D₁ ≤ D₂) : EpCode p ι :=
  ofZModSubmodule (rSubmodule D₁ ⊔ tSubmodule D₂) fun e x hx ↦ by
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨fun i ↦ (Ep.alpha p e * u i) • Ep.rEp p,
      ⟨fun i ↦ Ep.alpha p e * u i, D₁.smul_mem (Ep.alpha p e) hu, rfl⟩,
      fun i ↦ (Ep.beta p e * u i) • Ep.tEp p,
      ⟨fun i ↦ Ep.beta p e * u i, h (D₁.smul_mem (Ep.beta p e) hu), rfl⟩, ?_⟩
    funext i
    simp only [Pi.add_apply, mul_add]
    have hvt : e * (v i • Ep.tEp p) = 0 := by
      rw [mul_smul_comm, Ep.mul_tEp, smul_zero]
    rw [hvt, add_zero]
    conv_rhs => rw [Ep.tAdic_decomp e]
    simp only [add_mul, mul_smul]
    congr 1 <;> rw [smul_comm] <;> simp

@[simp] theorem resCode_ofResTor (D₁ D₂ : LinearCode (ZMod p) ι) (h : D₁ ≤ D₂) :
    resCode (ofResTor D₁ D₂ h) = D₁ := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x ∈ rSubmodule D₁ ⊔ tSubmodule D₂ at hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨_, ⟨u₀, hu₀, rfl⟩, _, ⟨v₀, _, rfl⟩, rfl⟩
    have heq : (fun i ↦ Ep.alpha p (((fun i ↦ u₀ i • Ep.rEp p) +
        (fun i ↦ v₀ i • Ep.tEp p)) i)) = u₀ := by
      funext i; simp
    rwa [heq]
  · intro hu
    refine ⟨fun i ↦ u i • Ep.rEp p, ?_, by funext i; simp⟩
    change (fun i ↦ u i • Ep.rEp p) ∈ rSubmodule D₁ ⊔ tSubmodule D₂
    exact Submodule.mem_sup_left ⟨u, hu, rfl⟩

@[simp] theorem torCode_ofResTor (D₁ D₂ : LinearCode (ZMod p) ι) (h : D₁ ≤ D₂) :
    torCode (ofResTor D₁ D₂ h) = D₂ := by
  ext v
  constructor
  · intro hv
    change (fun i ↦ v i • Ep.tEp p) ∈ rSubmodule D₁ ⊔ tSubmodule D₂ at hv
    rw [Submodule.mem_sup] at hv
    rcases hv with ⟨_, ⟨u₀, _, rfl⟩, _, ⟨v₀, hv₀, rfl⟩, hsum⟩
    have hv_eq : v = v₀ := by
      funext i
      have hi := congrFun hsum i
      have h0 : u₀ i • Ep.rEp p + v₀ i • Ep.tEp p =
          (0 : ZMod p) • Ep.rEp p + v i • Ep.tEp p := by
        simpa using hi
      exact (Ep.tAdic_unique h0).2.symm
    rwa [hv_eq]
  · intro hv
    change (fun i ↦ v i • Ep.tEp p) ∈ rSubmodule D₁ ⊔ tSubmodule D₂
    exact Submodule.mem_sup_right ⟨v, hv, rfl⟩

/-- Every $E_p$-linear code $C$ is uniquely determined by $\mathrm{Res}(C)$ and $\mathrm{Tor}(C)$:
$C = \mathrm{ofResTor}(\mathrm{Res}(C), \mathrm{Tor}(C))$. -/
theorem eq_ofResTor (C : EpCode p ι) :
    C = ofResTor (resCode C) (torCode C) (resCode_le_torCode C) := by
  ext x
  change x ∈ C.toZModSubmodule ↔ x ∈ rSubmodule (resCode C) ⊔ tSubmodule (torCode C)
  rw [toZModSubmodule_eq_sup]

/-- Linear isomorphism $D \simeq_{\mathbb{F}_p} r D$. -/
def rSubmoduleEquiv (D : LinearCode (ZMod p) ι) : D ≃ₗ[ZMod p] rSubmodule D where
  toFun u := ⟨fun i ↦ u.1 i • Ep.rEp p, ⟨u.1, u.2, rfl⟩⟩
  map_add' u v := by ext1; funext i; simp [add_smul]
  map_smul' c u := by ext1; funext i; simp [mul_smul]
  invFun x := ⟨fun i ↦ Ep.alpha p (x.1 i), by
    rcases x.2 with ⟨u, hu, hux⟩
    have : (fun i ↦ Ep.alpha p (x.1 i)) = u := by
      funext i
      have hxi : (x.1 : ι → Ep p) i = u i • Ep.rEp p := (congrFun hux i).symm
      rw [hxi]
      simp
    rwa [this]⟩
  left_inv u := by ext1; funext i; simp
  right_inv x := by
    rcases x.2 with ⟨u, hu, hux⟩
    ext1
    funext i
    change (Ep.alpha p) ((x.1 : ι → Ep p) i) • Ep.rEp p = (x.1 : ι → Ep p) i
    rw [← congrFun hux i]
    simp

/-- Linear isomorphism $D \simeq_{\mathbb{F}_p} t D$. -/
def tSubmoduleEquiv (D : LinearCode (ZMod p) ι) : D ≃ₗ[ZMod p] tSubmodule D where
  toFun v := ⟨fun i ↦ v.1 i • Ep.tEp p, ⟨v.1, v.2, rfl⟩⟩
  map_add' u v := by ext1; funext i; simp [add_smul]
  map_smul' c v := by ext1; funext i; simp [mul_smul]
  invFun x := ⟨fun i ↦ Ep.beta p (x.1 i), by
    rcases x.2 with ⟨v, hv, hvx⟩
    have : (fun i ↦ Ep.beta p (x.1 i)) = v := by
      funext i
      have hxi : (x.1 : ι → Ep p) i = v i • Ep.tEp p := (congrFun hvx i).symm
      rw [hxi]
      simp
    rwa [this]⟩
  left_inv v := by ext1; funext i; simp
  right_inv x := by
    rcases x.2 with ⟨v, hv, hvx⟩
    ext1
    funext i
    change (Ep.beta p) ((x.1 : ι → Ep p) i) • Ep.tEp p = (x.1 : ι → Ep p) i
    rw [← congrFun hvx i]
    simp

/-- Canonical $\mathbb{F}_p$-linear isomorphism
$\mathrm{Res}(C) \times \mathrm{Tor}(C) \simeq_{\mathbb{F}_p} C$
given by $(u, v) \mapsto r u + t v$. -/
def resProdTorEquiv (C : EpCode p ι) :
    (resCode C × torCode C) ≃ₗ[ZMod p] C.toZModSubmodule where
  toFun q :=
    ⟨(fun i ↦ q.1.1 i • Ep.rEp p) + (fun i ↦ q.2.1 i • Ep.tEp p),
      C.add_mem (rSubmodule_resCode_le C ⟨q.1.1, q.1.2, rfl⟩) q.2.2⟩
  map_add' q₁ q₂ := by
    ext1
    funext i
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
    abel
  map_smul' c q := by
    ext1
    funext i
    simp [mul_smul, smul_add]
  invFun x :=
    ⟨⟨fun i ↦ Ep.alpha p (x.1 i), (mem_iff_alpha_beta C x.1).mp x.2 |>.1⟩,
     ⟨fun i ↦ Ep.beta p (x.1 i), (mem_iff_alpha_beta C x.1).mp x.2 |>.2⟩⟩
  left_inv q := by
    ext i <;> simp
  right_inv x := by
    ext1
    funext i
    exact (Ep.tAdic_decomp (x.1 i)).symm

/-- Cardinality formula $|C| = |\mathrm{Res}(C)| \cdot |\mathrm{Tor}(C)|$ for a finite
$E_p$-linear code. -/
theorem natCard_eq_mul (C : EpCode p ι) :
    Nat.card C = Nat.card (resCode C) * Nat.card (torCode C) := by
  have hcard : Nat.card C = Nat.card C.toZModSubmodule := rfl
  rw [hcard, ← Nat.card_congr (resProdTorEquiv C).toEquiv, Nat.card_prod]

end ResidueAndTorsion

section ResidueAndTorsionPrime

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- Dimension formula $\dim_{\mathbb{F}_p} C = \dim_{\mathbb{F}_p} \mathrm{Res}(C) +
\dim_{\mathbb{F}_p} \mathrm{Tor}(C)$. -/
theorem finrank_eq_add [Finite ι] (C : EpCode p ι) :
    Module.finrank (ZMod p) C.toZModSubmodule =
      Module.finrank (ZMod p) (resCode C) + Module.finrank (ZMod p) (torCode C) := by
  rw [← LinearEquiv.finrank_eq (resProdTorEquiv C), Module.finrank_prod]

/-- Cardinality formula $|C| = p^{2 m_1 + m_2}$ where $m_1 = \dim_{\mathbb{F}_p} \mathrm{Res}(C)$
and $m_1 + m_2 = \dim_{\mathbb{F}_p} \mathrm{Tor}(C)$. -/
theorem natCard_eq_pow [Finite ι] (C : EpCode p ι) :
    Nat.card C = p ^ (2 * Module.finrank (ZMod p) (resCode C) +
      (Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C))) := by
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  have hexp : 2 * Module.finrank (ZMod p) (resCode C) +
      (Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C)) =
      Module.finrank (ZMod p) (resCode C) + Module.finrank (ZMod p) (torCode C) := by omega
  rw [hexp, pow_add, natCard_eq_mul,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := resCode C),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := torCode C),
    Nat.card_zmod]

end ResidueAndTorsionPrime

end EpCode

end Papers.arxiv_2501_03016
