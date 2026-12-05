module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Relational
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Minions, Polymorphisms, Free Structures, and Relaxation Characterizations

This module formalizes the minion-theoretic core of Larrauri (`arXiv:2504.04639`, Section 2 and
Section 7):

- Abstract minions (`Minion`), minion homomorphisms (`MinionHom`, `HasMinionHom`), minion
  isomorphisms (`MinionIso`), partial homomorphisms/isomorphisms up to arity `h`
  (`PartialMinionHom`, `HasPartialMinionHom`, `PartialMinionIso`), local finiteness
  (`IsLocallyFinite`), and disjoint unions of minions (`Minion.disjointUnion`).
- Cyclic elements (`IsCyclic`) and weak near-unanimity elements (`IsWNU`).
- Polymorphism minions `polMinion A B` (`Pol(A, B)`), projection minion `projMinion`, and the
  relaxation minions `aipMinion` (`M_AIP`), `blpMinion` (`M_BLP`), and `blpAipMinion`
  (`M_{BLP+AIP}`), together with canonical `Primcodable` encodings of `M_AIP` and `M_BLP`.
- Free structures `freeStruct M A` (`F_M(A)`), the fundamental adjunction
  `freeStruct_hasHom_iff_hasMinionHom` (`F_M(A) → B ↔ M → Pol(A, B)`),
  **Fact `fact:rounding_to_pcsp`** (`algAccepts_iff_hasHom_freeStruct`), and
  **Theorem `th:algorithm_characterization`** (`algSolves_iff_hasMinionHom`).
-/

public section

namespace Papers.arxiv_2504_04639

/-- An abstract minion: a family of sets `Elem n` indexed by positive arities `n : ℕ+`, with
covariant minoring operations along maps `Fin n → Fin m` (`main.tex:418-424`). -/
structure Minion where
  /-- The `n`-ary elements of the minion. -/
  Elem : ℕ+ → Type*
  /-- Minoring operation `f ↦ f^π` along `π : Fin n → Fin m`. -/
  minor : ∀ {n m : ℕ+}, Elem n → (Fin n → Fin m) → Elem m
  /-- Minoring along the identity map is the identity. -/
  minor_id : ∀ {n : ℕ+} (f : Elem n), minor f id = f
  /-- Functoriality: `f^(π₁ ∘ π₂) = (f^π₂)^π₁`. -/
  minor_comp : ∀ {n m k : ℕ+} (f : Elem n) (π₁ : Fin m → Fin k) (π₂ : Fin n → Fin m),
    minor f (π₁ ∘ π₂) = minor (minor f π₂) π₁

/-- A minion is locally finite when each arity slice `M.Elem n` is finite (`main.tex:424`). -/
@[expose] def Minion.IsLocallyFinite (M : Minion) : Prop :=
  ∀ n : ℕ+, Finite (M.Elem n)

/-- A minion homomorphism `M → N` preserves arities and minoring operations (`main.tex:429`). -/
@[ext] structure MinionHom (M N : Minion) where
  /-- Map on `n`-ary elements for each positive arity `n`. -/
  toFun : ∀ {n : ℕ+}, M.Elem n → N.Elem n
  /-- Preservation of minoring operations. -/
  map_minor : ∀ {n m : ℕ+} (f : M.Elem n) (π : Fin n → Fin m),
    toFun (M.minor f π) = N.minor (toFun f) π

/-- Identity minion homomorphism. -/
@[expose] def MinionHom.id (M : Minion) : MinionHom M M where
  toFun f := f
  map_minor _ _ := rfl

/-- Composition of minion homomorphisms. -/
@[expose] def MinionHom.comp {M N P : Minion} (g : MinionHom N P) (f : MinionHom M N) :
    MinionHom M P where
  toFun x := g.toFun (f.toFun x)
  map_minor x π := by rw [f.map_minor, g.map_minor]

/-- Existence of a minion homomorphism `M → N`. -/
@[expose] def HasMinionHom (M N : Minion) : Prop := Nonempty (MinionHom M N)

theorem HasMinionHom.refl (M : Minion) : HasMinionHom M M := ⟨MinionHom.id M⟩

theorem HasMinionHom.trans {M N P : Minion} (h1 : HasMinionHom M N) (h2 : HasMinionHom N P) :
    HasMinionHom M P :=
  let ⟨f⟩ := h1; let ⟨g⟩ := h2; ⟨g.comp f⟩

/-- An isomorphism between two minions. -/
structure MinionIso (M N : Minion) where
  /-- Forward bijection on each arity slice. -/
  toEquiv : ∀ {n : ℕ+}, M.Elem n ≃ N.Elem n
  /-- Preservation of minoring operations. -/
  map_minor : ∀ {n m : ℕ+} (f : M.Elem n) (π : Fin n → Fin m),
    toEquiv (M.minor f π) = N.minor (toEquiv f) π

/-- Forward homomorphism of a minion isomorphism. -/
def MinionIso.toHom {M N : Minion} (e : MinionIso M N) : MinionHom M N where
  toFun f := e.toEquiv f
  map_minor := e.map_minor

/-- Inverse of a minion isomorphism. -/
def MinionIso.symm {M N : Minion} (e : MinionIso M N) : MinionIso N M where
  toEquiv := e.toEquiv.symm
  map_minor f π := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_minor, e.toEquiv.apply_symm_apply]

/-- A partial minion homomorphism `M ⇀^h N` defined on all elements of arity at most `h`
(`main.tex:432-433`). -/
@[ext] structure PartialMinionHom (M N : Minion) (h : ℕ+) where
  /-- Map on elements of arity `n ≤ h`. -/
  toFun : ∀ {n : ℕ+}, n ≤ h → M.Elem n → N.Elem n
  /-- Preservation of minoring operations whenever both arities are at most `h`. -/
  map_minor : ∀ {n m : ℕ+} (hn : n ≤ h) (hm : m ≤ h) (f : M.Elem n) (π : Fin n → Fin m),
    toFun hm (M.minor f π) = N.minor (toFun hn f) π

/-- Restrict a total minion homomorphism to a partial homomorphism up to arity `h`. -/
@[expose] def MinionHom.toPartial {M N : Minion} (F : MinionHom M N) (h : ℕ+) :
    PartialMinionHom M N h where
  toFun _ f := F.toFun f
  map_minor _ _ f π := F.map_minor f π

/-- Composition of partial minion homomorphisms up to arity `h`. -/
@[expose] def PartialMinionHom.comp {M N P : Minion} {h : ℕ+}
    (g : PartialMinionHom N P h) (f : PartialMinionHom M N h) : PartialMinionHom M P h where
  toFun hn x := g.toFun hn (f.toFun hn x)
  map_minor hn hm x π := by rw [f.map_minor hn hm, g.map_minor hn hm]

/-- Existence of a partial minion homomorphism `M ⇀^h N`. -/
@[expose] def HasPartialMinionHom (M N : Minion) (h : ℕ+) : Prop :=
  Nonempty (PartialMinionHom M N h)

/-- A partial minion isomorphism up to arity `h`. -/
structure PartialMinionIso (M N : Minion) (h : ℕ+) where
  /-- Bijection on each arity slice `n ≤ h`. -/
  toEquiv : ∀ {n : ℕ+}, n ≤ h → M.Elem n ≃ N.Elem n
  /-- Preservation of minoring operations up to arity `h`. -/
  map_minor : ∀ {n m : ℕ+} (hn : n ≤ h) (hm : m ≤ h) (f : M.Elem n) (π : Fin n → Fin m),
    toEquiv hm (M.minor f π) = N.minor (toEquiv hn f) π

/-- Forward partial homomorphism of a partial isomorphism. -/
def PartialMinionIso.toPartialHom {M N : Minion} {h : ℕ+}
    (e : PartialMinionIso M N h) : PartialMinionHom M N h where
  toFun hn f := e.toEquiv hn f
  map_minor := e.map_minor

/-- Inverse partial isomorphism. -/
def PartialMinionIso.symm {M N : Minion} {h : ℕ+}
    (e : PartialMinionIso M N h) : PartialMinionIso N M h where
  toEquiv hn := (e.toEquiv hn).symm
  map_minor hn hm f π := by
    apply (e.toEquiv hm).injective
    rw [(e.toEquiv hm).apply_symm_apply, e.map_minor hn hm, (e.toEquiv hn).apply_symm_apply]

/-- Disjoint union `⨆_{j ∈ J} M_j` of an indexed family of minions. -/
@[expose] def Minion.disjointUnion {ι : Type*} (F : ι → Minion) : Minion where
  Elem n := Σ j : ι, (F j).Elem n
  minor p π := ⟨p.1, (F p.1).minor p.2 π⟩
  minor_id p := by cases p; simp [Minion.minor_id]
  minor_comp p π₁ π₂ := by cases p; simp [Minion.minor_comp]

@[simp] theorem Minion.disjointUnion_minor {ι : Type*} (F : ι → Minion) {n m : ℕ+}
    (j : ι) (f : (F j).Elem n) (π : Fin n → Fin m) :
    (Minion.disjointUnion F).minor ⟨j, f⟩ π = ⟨j, (F j).minor f π⟩ := rfl

/-- Canonical injection homomorphism from the `j`-th summand into a disjoint union of minions. -/
def Minion.disjointUnionInl {ι : Type*} (F : ι → Minion) (j : ι) :
    MinionHom (F j) (Minion.disjointUnion F) where
  toFun f := ⟨j, f⟩
  map_minor _ _ := rfl

/-- Homomorphisms out of a disjoint union of minions correspond to families of homomorphisms. -/
theorem Minion.hasMinionHom_disjointUnion_iff {ι : Type*} (F : ι → Minion) (N : Minion) :
    HasMinionHom (Minion.disjointUnion F) N ↔ ∀ j, HasMinionHom (F j) N := by
  constructor
  · rintro ⟨H⟩ j
    exact ⟨H.comp (Minion.disjointUnionInl F j)⟩
  · intro h
    let f : ∀ j, MinionHom (F j) N := fun j => Classical.choice (h j)
    exact ⟨{
      toFun := fun p => (f p.1).toFun p.2
      map_minor := fun p π => (f p.1).map_minor p.2 π }⟩

/-! ### Cyclic and Weak Near-Unanimity Elements -/

/-- The cyclic shift map `i ↦ (i + 1) mod n` on `Fin n`. -/
@[expose] def cyclicShift (n : ℕ+) : Fin n → Fin n :=
  fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ n.pos⟩

/-- An `n`-ary element `p ∈ M(n)` is cyclic if `p = p^σ` for the cyclic shift `σ`
(`main.tex:425`). -/
@[expose] def Minion.IsCyclic {M : Minion} {n : ℕ+} (p : M.Elem n) : Prop :=
  M.minor p (cyclicShift n) = p

theorem Minion.isCyclic_iff {M : Minion} {n : ℕ+} (p : M.Elem n) :
    M.IsCyclic p ↔ M.minor p (cyclicShift n) = p := Iff.rfl

/-- Map `σ_i : Fin n → Fin (2 : ℕ+)` sending `i ↦ 0` and all `j ≠ i` to `1` (`main.tex:427`). -/
@[expose] def wnuMap {n : ℕ+} (i : Fin n) : Fin n → Fin (2 : ℕ+) :=
  fun j => if j = i then ⟨0, by decide⟩ else ⟨1, by decide⟩

@[simp] theorem wnuMap_self {n : ℕ+} (i : Fin n) : wnuMap i i = ⟨0, by decide⟩ := by
  simp [wnuMap]

@[simp] theorem wnuMap_of_ne {n : ℕ+} {i j : Fin n} (h : j ≠ i) :
    wnuMap i j = ⟨1, by decide⟩ := by
  simp [wnuMap, h]

theorem wnuMap_eq_zero_iff {n : ℕ+} (i j : Fin n) : wnuMap i j = ⟨0, by decide⟩ ↔ j = i := by
  dsimp only [wnuMap]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem wnuMap_eq_one_iff {n : ℕ+} (i j : Fin n) : wnuMap i j = ⟨1, by decide⟩ ↔ j ≠ i := by
  dsimp only [wnuMap]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- An `n`-ary element `p ∈ M(n)` is a weak near-unanimity (WNU) element if `p^{σ_i} = p^{σ_j}`
for all `i, j : Fin n` (`main.tex:426-427`). -/
@[expose] def Minion.IsWNU {M : Minion} {n : ℕ+} (p : M.Elem n) : Prop :=
  ∀ i j : Fin n, M.minor p (wnuMap i) = M.minor p (wnuMap j)

/-- Minion homomorphisms preserve cyclic elements. -/
theorem MinionHom.map_isCyclic {M N : Minion} (F : MinionHom M N) {n : ℕ+} {p : M.Elem n}
    (hp : M.IsCyclic p) : N.IsCyclic (F.toFun p) := by
  unfold Minion.IsCyclic at hp ⊢
  rw [← F.map_minor, hp]

/-- Minion homomorphisms preserve WNU elements. -/
theorem MinionHom.map_isWNU {M N : Minion} (F : MinionHom M N) {n : ℕ+} {p : M.Elem n}
    (hp : M.IsWNU p) : N.IsWNU (F.toFun p) := by
  intro i j
  rw [← F.map_minor, ← F.map_minor, hp i j]

/-! ### Polymorphism, Projection, and Relaxation Minions -/

/-- The polymorphism minion `Pol(A, B)` of a pair of `Σ`-structures (`main.tex:427-428`). -/
@[expose] def polMinion {sig : RelSig} (A B : RelStruct sig) : Minion where
  Elem n := RelHom (A.pow n) B
  minor f π :=
    { toFun := fun a => f (a ∘ π)
      map_rel := fun R t ht => by
        have ht' : (fun i j => t i (π j)) ∈ (A.pow _).Rel R := fun j => ht (π j)
        exact f.map_rel R (fun i j => t i (π j)) ht' }
  minor_id f := by ext a; rfl
  minor_comp f π₁ π₂ := by ext a; rfl

theorem polMinion_minor_toFun {sig : RelSig} {A B : RelStruct sig} {n m : ℕ+}
    (f : (polMinion A B).Elem n) (π : Fin n → Fin m) (a : Fin m → A.Dom) :
    ((polMinion A B).minor f π).toFun a = f.toFun (a ∘ π) := rfl

/-- The projection minion `𝒫` with `𝒫(n) = Fin n` and `j^π = π j` (`main.tex:1136`). -/
@[expose] def projMinion : Minion where
  Elem n := Fin n
  minor j π := π j
  minor_id _ := rfl
  minor_comp _ _ _ := rfl

/-- An `n`-ary element of `M_AIP`: an integer tuple `f : Fin n → ℤ` summing to `1`
(`main.tex:437`). -/
@[ext] structure AIPElem (n : ℕ+) where
  /-- Coordinate values in `ℤ`. -/
  val : Fin n → ℤ
  /-- Affine sum condition `∑ i, val i = 1`. -/
  sum_eq : ∑ i : Fin n, val i = 1

/-- Minoring on `M_AIP`: `(f^π)(i) = ∑_{j ∈ π⁻¹(i)} f(j)` (`main.tex:439`). -/
@[expose] def AIPElem.minor {n m : ℕ+} (f : AIPElem n) (π : Fin n → Fin m) : AIPElem m where
  val i := ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j
  sum_eq := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (f := f.val) (fun _ _ => Finset.mem_univ _)
    simpa [f.sum_eq] using h

/-- Coordinate formula for `AIPElem.minor`. -/
@[simp] theorem AIPElem.minor_val {n m : ℕ+} (f : AIPElem n) (π : Fin n → Fin m) (i : Fin m) :
    (f.minor π).val i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j := rfl

/-- The affine integer programming minion `M_AIP` (`main.tex:437-439`). -/
@[expose] def aipMinion : Minion where
  Elem n := AIPElem n
  minor f π := f.minor π
  minor_id f := by
    ext i
    simp [AIPElem.minor, Finset.filter_eq']
  minor_comp f π₁ π₂ := by
    ext k
    simp only [AIPElem.minor]
    have h := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : Fin _ => π₁ (π₂ x) = k))
      (t := Finset.univ.filter (fun y : Fin _ => π₁ y = k))
      (g := π₂) (f := f.val)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
    change ∑ x ∈ Finset.univ.filter (fun x : Fin _ => π₁ (π₂ x) = k), f.val x = _
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj, h⟩⟩

/-- An `n`-ary element of `M_BLP`: a nonnegative rational tuple `f : Fin n → ℚ` summing to `1`
(`main.tex:440`). -/
@[ext] structure BLPElem (n : ℕ+) where
  /-- Coordinate values in `ℚ`. -/
  val : Fin n → ℚ
  /-- Nonnegativity `0 ≤ val i`. -/
  nonneg : ∀ i, 0 ≤ val i
  /-- Sum condition `∑ i, val i = 1`. -/
  sum_eq : ∑ i : Fin n, val i = 1

/-- Every coordinate of a `BLPElem` is at most `1`. -/
theorem BLPElem.le_one {n : ℕ+} (f : BLPElem n) (i : Fin n) : f.val i ≤ 1 := by
  have hle : f.val i ≤ ∑ j : Fin n, f.val j :=
    Finset.single_le_sum (fun j _ => f.nonneg j) (Finset.mem_univ i)
  linarith [f.sum_eq]

/-- Minoring on `M_BLP`: `(f^π)(i) = ∑_{j ∈ π⁻¹(i)} f(j)` (`main.tex:440`). -/
@[expose] def BLPElem.minor {n m : ℕ+} (f : BLPElem n) (π : Fin n → Fin m) : BLPElem m where
  val i := ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j
  nonneg _ := Finset.sum_nonneg fun j _ => f.nonneg j
  sum_eq := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (f := f.val) (fun _ _ => Finset.mem_univ _)
    simpa [f.sum_eq] using h

/-- Coordinate formula for `BLPElem.minor`. -/
@[simp] theorem BLPElem.minor_val {n m : ℕ+} (f : BLPElem n) (π : Fin n → Fin m) (i : Fin m) :
    (f.minor π).val i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), f.val j := rfl

/-- The basic linear programming minion `M_BLP` (`main.tex:440`). -/
@[expose] def blpMinion : Minion where
  Elem n := BLPElem n
  minor f π := f.minor π
  minor_id f := by
    ext i
    simp [BLPElem.minor, Finset.filter_eq']
  minor_comp f π₁ π₂ := by
    ext k
    simp only [BLPElem.minor]
    have h := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x : Fin _ => π₁ (π₂ x) = k))
      (t := Finset.univ.filter (fun y : Fin _ => π₁ y = k))
      (g := π₂) (f := f.val)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx)
    change ∑ x ∈ Finset.univ.filter (fun x : Fin _ => π₁ (π₂ x) = k), f.val x = _
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hj, h⟩⟩

/-- An `n`-ary element of `M_{BLP+AIP}`: a compatible pair `(f, g) ∈ M_BLP(n) × M_AIP(n)`
where `f i = 0 → g i = 0` (`main.tex:440`). -/
@[ext] structure BLPAIPElem (n : ℕ+) where
  /-- Rational `BLP` component. -/
  blp : BLPElem n
  /-- Integer `AIP` component. -/
  aip : AIPElem n
  /-- Support compatibility: zero in `BLP` implies zero in `AIP`. -/
  supp : ∀ i, blp.val i = 0 → aip.val i = 0

/-- Componentwise minoring on `M_{BLP+AIP}` (`main.tex:441`). -/
@[expose] def BLPAIPElem.minor {n m : ℕ+} (p : BLPAIPElem n) (π : Fin n → Fin m) :
    BLPAIPElem m where
  blp := p.blp.minor π
  aip := p.aip.minor π
  supp i hi := by
    simp only [BLPElem.minor] at hi
    have hall : ∀ j ∈ Finset.univ.filter (fun j : Fin n => π j = i), p.blp.val j = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p.blp.nonneg j)).mp hi
    simp only [AIPElem.minor]
    exact Finset.sum_eq_zero fun j hj => p.supp j (hall j hj)

/-- `BLP` component of `BLPAIPElem.minor`. -/
@[simp] theorem BLPAIPElem.minor_blp {n m : ℕ+} (p : BLPAIPElem n) (π : Fin n → Fin m) :
    (p.minor π).blp = p.blp.minor π := rfl

/-- `AIP` component of `BLPAIPElem.minor`. -/
@[simp] theorem BLPAIPElem.minor_aip {n m : ℕ+} (p : BLPAIPElem n) (π : Fin n → Fin m) :
    (p.minor π).aip = p.aip.minor π := rfl

/-- The combined `BLP + AIP` minion `M_{BLP+AIP}` (`main.tex:440-441`). -/
@[expose] def blpAipMinion : Minion where
  Elem n := BLPAIPElem n
  minor p π := p.minor π
  minor_id p := by
    ext i
    · exact congrFun (congrArg BLPElem.val (blpMinion.minor_id p.blp)) i
    · exact congrFun (congrArg AIPElem.val (aipMinion.minor_id p.aip)) i
  minor_comp p π₁ π₂ := by
    ext i
    · exact congrFun (congrArg BLPElem.val (blpMinion.minor_comp p.blp π₁ π₂)) i
    · exact congrFun (congrArg AIPElem.val (aipMinion.minor_comp p.aip π₁ π₂)) i

/-- Select the characterizing minion `M_Q` for `Q ∈ {AIP, BLP, BLP+AIP}`. -/
@[expose] def relaxMinion : RelaxAlg → Minion
  | .aip => aipMinion
  | .blp => blpMinion
  | .blpAip => blpAipMinion

/-! ### Free Structures and Relaxation Characterization (`th:algorithm_characterization`) -/

/-- Construct a positive natural number `ℕ+` with head type `ℕ+` (avoiding `{n // 0 < n}`
transparency mismatches in tactics). -/
@[expose] def pnatOfPos (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩

@[simp] theorem val_pnatOfPos (n : ℕ) (h : 0 < n) : (pnatOfPos n h : ℕ) = n := rfl

/-- The free structure `F_M(A)` of a minion `M` generated by a finite `Σ`-structure `A`
with nonempty universe and nonempty relations, or generalized directly over `Fin A.size`
(`main.tex:1073-1074`). When `A.size = 0`, `F_M(A)` has empty universe; when `R^A` is empty,
`R^{F_M(A)}` is empty. -/
@[expose] def freeStruct {sig : RelSig} (M : Minion) (A : FinRelStruct sig) : RelStruct sig where
  Dom := if h : 0 < A.size then M.Elem (pnatOfPos A.size h) else PEmpty
  Rel R :=
    if hA : 0 < A.size then
      if hR : 0 < (A.rels R).length then
        {t | ∃ g : M.Elem (pnatOfPos (A.rels R).length hR),
          ∀ i : Fin (sig.ar R),
            t i = cast (by simp [hA])
              (M.minor (m := pnatOfPos A.size hA) g fun r => (A.rels R)[r.val] i)}
      else ∅
    else ∅

/-- Special case of `freeStruct` when `0 < A.size`: universe is literally
`M.Elem (pnatOfPos A.size hA)`. -/
def freeStructDomEquiv {sig : RelSig} (M : Minion) {A : FinRelStruct sig} (hA : 0 < A.size) :
    (freeStruct M A).Dom ≃ M.Elem (pnatOfPos A.size hA) :=
  Equiv.cast (by simp [freeStruct, hA])

theorem freeStruct_dom_isEmpty {sig : RelSig} (M : Minion) {A : FinRelStruct sig}
    (hA : ¬ 0 < A.size) : IsEmpty (freeStruct M A).Dom :=
  ⟨fun x => (cast (by simp [freeStruct, hA]) x : PEmpty).elim⟩

/-- Relation membership characterization in `freeStruct M A` when `0 < A.size`. -/
theorem freeStruct_mem_rel_iff {sig : RelSig} (M : Minion) {A : FinRelStruct sig}
    (hA : 0 < A.size) (R : sig.Sym) (t : Fin (sig.ar R) → (freeStruct M A).Dom) :
    t ∈ (freeStruct M A).Rel R ↔ ∃ hR : 0 < (A.rels R).length,
      ∃ g : M.Elem (pnatOfPos (A.rels R).length hR),
        ∀ i : Fin (sig.ar R),
          freeStructDomEquiv M hA (t i) =
            M.minor (m := pnatOfPos A.size hA) g fun r => (A.rels R)[r.val] i := by
  change t ∈ (if hA' : 0 < A.size then
    if hR : 0 < (A.rels R).length then
      {u | ∃ g : M.Elem (pnatOfPos (A.rels R).length hR),
        ∀ i : Fin (sig.ar R),
          u i = cast (by simp [freeStruct, hA'])
            (M.minor (m := pnatOfPos A.size hA') g fun r => (A.rels R)[r.val] i)}
    else ∅ else ∅) ↔ _
  conv_lhs => rw [dite_eq_left_of_eq_true (eq_true hA)]
  by_cases hR : 0 < (A.rels R).length
  · conv_lhs => rw [dite_eq_left_of_eq_true (eq_true hR)]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨hR, g, fun i => ?_⟩
      rw [hg i]
      simp [freeStructDomEquiv]
    · rintro ⟨_, g, hg⟩
      refine ⟨g, fun i => ?_⟩
      apply (freeStructDomEquiv M hA).injective
      rw [hg i]
      simp [freeStructDomEquiv]
  · conv_lhs => rw [dite_eq_right_of_eq_false (eq_false hR)]
    exact ⟨fun h => False.elim h, fun ⟨hR', _⟩ => (hR hR').elim⟩

/-- **Fact `fact:rounding_to_pcsp`** (`main.tex:1128-1133`): For `Q ∈ {AIP, BLP, BLP+AIP}` and
finite structures `A, I`, `Q` accepts `(A, I)` iff `I → F_{M_Q}(A)`. -/
theorem algAccepts_iff_hasHom_freeStruct {sig : RelSig} (Q : RelaxAlg) (A I : FinRelStruct sig) :
    AlgAccepts Q A I ↔ HasHom I.toRelStruct (freeStruct (relaxMinion Q) A) := by
  by_cases hA : 0 < A.size
  · cases Q with
    | aip =>
      constructor
      · rintro ⟨sol⟩
        refine ⟨⟨fun v => (freeStructDomEquiv aipMinion hA).symm
            ⟨sol.xv v, sol.sum_v v⟩, ?_⟩⟩
        intro R t ht
        change t ∈ I.rels R at ht
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ht
        have hR : 0 < (A.rels R).length := by
          by_contra h0
          have he : (A.rels R).length = 0 := by omega
          have := sol.sum_r R ⟨k, hk⟩
          simp [he] at this
        rw [freeStruct_mem_rel_iff _ hA]
        refine ⟨hR, ⟨sol.xr R ⟨k, hk⟩, sol.sum_r R ⟨k, hk⟩⟩, fun i => ?_⟩
        refine Eq.trans (Equiv.apply_symm_apply (freeStructDomEquiv aipMinion hA) _) ?_
        apply AIPElem.ext
        funext a
        have hi : t i = (I.rels R)[k] i := congrFun heq.symm i
        rw [hi]
        exact (sol.compat R ⟨k, hk⟩ i a).symm
      · rintro ⟨F⟩
        let xv (v : Fin I.size) : AIPElem (pnatOfPos A.size hA) :=
          freeStructDomEquiv aipMinion hA (F v)
        have hrel : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length),
            ∃ g : Fin (A.rels R).length → ℤ,
              (∑ rA, g rA = 1) ∧
              ∀ (i : Fin (sig.ar R)) (a : Fin A.size),
                ∑ rA ∈ Finset.univ.filter (fun rA : Fin (A.rels R).length =>
                    (A.rels R)[rA.val] i = a), g rA = (xv ((I.rels R)[rI.val] i)).val a := by
          intro R rI
          have hmem : (I.rels R)[rI.val] ∈ I.toRelStruct.Rel R := List.getElem_mem rI.isLt
          obtain ⟨hR, g, hg⟩ := (freeStruct_mem_rel_iff _ hA R _).mp (F.map_rel R _ hmem)
          refine ⟨g.val, g.sum_eq, fun i a => ?_⟩
          have hi : xv ((I.rels R)[rI.val] i) =
              aipMinion.minor (m := pnatOfPos A.size hA) g (fun r => (A.rels R)[r.val] i) := hg i
          exact (congrFun (congrArg AIPElem.val hi) a).symm
        choose xr hxr_sum hxr_compat using hrel
        exact ⟨⟨fun v => (xv v).val, xr, fun v => (xv v).sum_eq, hxr_sum, hxr_compat⟩⟩
    | blp =>
      constructor
      · rintro ⟨sol⟩
        refine ⟨⟨fun v => (freeStructDomEquiv blpMinion hA).symm
            ⟨sol.xv v, sol.xv_nonneg v, sol.sum_v v⟩, ?_⟩⟩
        intro R t ht
        change t ∈ I.rels R at ht
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ht
        have hR : 0 < (A.rels R).length := by
          by_contra h0
          have he : (A.rels R).length = 0 := by omega
          have := sol.sum_r R ⟨k, hk⟩
          simp [he] at this
        rw [freeStruct_mem_rel_iff _ hA]
        refine ⟨hR, ⟨sol.xr R ⟨k, hk⟩, sol.xr_nonneg R ⟨k, hk⟩, sol.sum_r R ⟨k, hk⟩⟩, fun i => ?_⟩
        refine Eq.trans (Equiv.apply_symm_apply (freeStructDomEquiv blpMinion hA) _) ?_
        apply BLPElem.ext
        funext a
        have hi : t i = (I.rels R)[k] i := congrFun heq.symm i
        rw [hi]
        exact (sol.compat R ⟨k, hk⟩ i a).symm
      · rintro ⟨F⟩
        let xv (v : Fin I.size) : BLPElem (pnatOfPos A.size hA) :=
          freeStructDomEquiv blpMinion hA (F v)
        have hrel : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length),
            ∃ g : Fin (A.rels R).length → ℚ,
              (∀ rA, 0 ≤ g rA) ∧ (∑ rA, g rA = 1) ∧
              ∀ (i : Fin (sig.ar R)) (a : Fin A.size),
                ∑ rA ∈ Finset.univ.filter (fun rA : Fin (A.rels R).length =>
                    (A.rels R)[rA.val] i = a), g rA = (xv ((I.rels R)[rI.val] i)).val a := by
          intro R rI
          have hmem : (I.rels R)[rI.val] ∈ I.toRelStruct.Rel R := List.getElem_mem rI.isLt
          obtain ⟨hR, g, hg⟩ := (freeStruct_mem_rel_iff _ hA R _).mp (F.map_rel R _ hmem)
          refine ⟨g.val, g.nonneg, g.sum_eq, fun i a => ?_⟩
          have hi : xv ((I.rels R)[rI.val] i) =
              blpMinion.minor (m := pnatOfPos A.size hA) g (fun r => (A.rels R)[r.val] i) := hg i
          exact (congrFun (congrArg BLPElem.val hi) a).symm
        choose xr hxr_nn hxr_sum hxr_compat using hrel
        exact ⟨⟨fun v => (xv v).val, xr, fun v => (xv v).nonneg, hxr_nn,
          fun v => (xv v).sum_eq, hxr_sum, hxr_compat⟩⟩
    | blpAip =>
      constructor
      · rintro ⟨sol⟩
        refine ⟨⟨fun v => (freeStructDomEquiv blpAipMinion hA).symm
            ⟨⟨sol.blp.xv v, sol.blp.xv_nonneg v, sol.blp.sum_v v⟩,
             ⟨sol.aip.xv v, sol.aip.sum_v v⟩, sol.supp_v v⟩, ?_⟩⟩
        intro R t ht
        change t ∈ I.rels R at ht
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp ht
        have hR : 0 < (A.rels R).length := by
          by_contra h0
          have he : (A.rels R).length = 0 := by omega
          have := sol.aip.sum_r R ⟨k, hk⟩
          simp [he] at this
        rw [freeStruct_mem_rel_iff _ hA]
        refine ⟨hR, ⟨⟨sol.blp.xr R ⟨k, hk⟩, sol.blp.xr_nonneg R ⟨k, hk⟩, sol.blp.sum_r R ⟨k, hk⟩⟩,
          ⟨sol.aip.xr R ⟨k, hk⟩, sol.aip.sum_r R ⟨k, hk⟩⟩, sol.supp_r R ⟨k, hk⟩⟩, fun i => ?_⟩
        refine Eq.trans (Equiv.apply_symm_apply (freeStructDomEquiv blpAipMinion hA) _) ?_
        have hi : t i = (I.rels R)[k] i := congrFun heq.symm i
        rw [hi]
        apply BLPAIPElem.ext
        · apply BLPElem.ext; funext a; exact (sol.blp.compat R ⟨k, hk⟩ i a).symm
        · apply AIPElem.ext; funext a; exact (sol.aip.compat R ⟨k, hk⟩ i a).symm
      · rintro ⟨F⟩
        let xv (v : Fin I.size) : BLPAIPElem (pnatOfPos A.size hA) :=
          freeStructDomEquiv blpAipMinion hA (F v)
        have hrel : ∀ (R : sig.Sym) (rI : Fin (I.rels R).length),
            ∃ g : BLPAIPElem (pnatOfPos (A.rels R).length
                ((freeStruct_mem_rel_iff _ hA R _).mp
                  (F.map_rel R _ (List.getElem_mem rI.isLt))).1),
              ∀ i : Fin (sig.ar R),
                xv ((I.rels R)[rI.val] i) =
                  blpAipMinion.minor (m := pnatOfPos A.size hA) g
                    (fun r => (A.rels R)[r.val] i) := by
          intro R rI
          obtain ⟨hR, g, hg⟩ :=
            (freeStruct_mem_rel_iff _ hA R _).mp (F.map_rel R _ (List.getElem_mem rI.isLt))
          exact ⟨g, fun i => hg i⟩
        choose gr hgr using hrel
        exact ⟨{
          blp :=
            { xv := fun v => (xv v).blp.val
              xr := fun R rI => (gr R rI).blp.val
              xv_nonneg := fun v => (xv v).blp.nonneg
              xr_nonneg := fun R rI => (gr R rI).blp.nonneg
              sum_v := fun v => (xv v).blp.sum_eq
              sum_r := fun R rI => (gr R rI).blp.sum_eq
              compat := fun R rI i a =>
                (congrFun (congrArg (fun p => p.blp.val) (hgr R rI i)) a).symm }
          aip :=
            { xv := fun v => (xv v).aip.val
              xr := fun R rI => (gr R rI).aip.val
              sum_v := fun v => (xv v).aip.sum_eq
              sum_r := fun R rI => (gr R rI).aip.sum_eq
              compat := fun R rI i a =>
                (congrFun (congrArg (fun p => p.aip.val) (hgr R rI i)) a).symm }
          supp_v := fun v => (xv v).supp
          supp_r := fun R rI => (gr R rI).supp }⟩
  · have hA0 : A.size = 0 := by omega
    by_cases hI : 0 < I.size
    · have hnoHom : ¬ HasHom I.toRelStruct (freeStruct (relaxMinion Q) A) := by
        rintro ⟨F⟩
        have x := F ⟨0, hI⟩
        simp only [freeStruct, hA, ↓reduceDIte] at x
        exact x.elim
      have hnoAcc : ¬ AlgAccepts Q A I := by
        cases Q with
        | aip =>
          rintro ⟨sol⟩
          have := sol.sum_v ⟨0, hI⟩
          simp [hA0] at this
        | blp =>
          rintro ⟨sol⟩
          have := sol.sum_v ⟨0, hI⟩
          simp [hA0] at this
        | blpAip =>
          rintro ⟨sol⟩
          have := sol.aip.sum_v ⟨0, hI⟩
          simp [hA0] at this
      exact iff_of_false hnoAcc hnoHom
    · have hI0 : I.size = 0 := by omega
      have hHom : HasHom I.toRelStruct (freeStruct (relaxMinion Q) A) :=
        ⟨⟨fun v => (by have := v.isLt; omega : False).elim,
          fun R t _ => (by have := (t ⟨0, (sig.ar R).pos⟩).isLt; omega : False).elim⟩⟩
      have hAcc : AlgAccepts Q A I := by
        have hrempty : ∀ R, (I.rels R).length = 0 := fun R => by
          by_contra hne
          have hpos : 0 < (I.rels R).length := Nat.pos_of_ne_zero hne
          have hlt := (((I.rels R)[0]'hpos) ⟨0, (sig.ar R).pos⟩).isLt
          omega
        cases Q with
        | aip =>
          exact ⟨⟨fun v => (by have := v.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
            fun v => (by have := v.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim⟩⟩
        | blp =>
          exact ⟨⟨fun v => (by have := v.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
            fun v => (by have := v.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
            fun v => (by have := v.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
            fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim⟩⟩
        | blpAip =>
          exact ⟨{
            blp := ⟨fun v => (by have := v.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
              fun v => (by have := v.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
              fun v => (by have := v.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim⟩
            aip := ⟨fun v => (by have := v.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
              fun v => (by have := v.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim,
              fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim⟩
            supp_v := fun v => (by have := v.isLt; omega : False).elim
            supp_r := fun R rI => (by have := hrempty R; have := rI.isLt; omega : False).elim }⟩
      exact iff_of_true hAcc hHom

/-- Fundamental adjunction between free structures and polymorphism minions (BBKO21):
for any minion `M` and finite structure `A`, `F_M(A) → B ↔ M → Pol(A, B)`. -/
theorem freeStruct_hasHom_iff_hasMinionHom {sig : RelSig} (M : Minion) (A : FinRelStruct sig)
    (B : RelStruct sig) :
    HasHom (freeStruct M A) B ↔ HasMinionHom M (polMinion A.toRelStruct B) := by
  by_cases hA : 0 < A.size
  · constructor
    · rintro ⟨h⟩
      refine ⟨{
        toFun := fun {n} f =>
          { toFun := fun a => h ((freeStructDomEquiv M hA).symm
              (M.minor (m := pnatOfPos A.size hA) f a))
            map_rel := fun R t ht => by
              have hmem : ∀ j : Fin n, ∃ idx : Fin (A.rels R).length,
                  (A.rels R)[idx.val] = fun i => t i j := fun j => by
                obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (ht j)
                exact ⟨⟨k, hk⟩, heq⟩
              choose idx hidx using hmem
              have hR : 0 < (A.rels R).length := Fin.pos (idx ⟨0, n.pos⟩)
              have hrel : (fun i => (freeStructDomEquiv M hA).symm
                    (M.minor (m := pnatOfPos A.size hA) f (t i))) ∈ (freeStruct M A).Rel R := by
                rw [freeStruct_mem_rel_iff M hA]
                refine ⟨hR, M.minor (m := pnatOfPos (A.rels R).length hR) f idx, fun i => ?_⟩
                refine Eq.trans (Equiv.apply_symm_apply (freeStructDomEquiv M hA) _) ?_
                have hcomp := M.minor_comp (m := pnatOfPos (A.rels R).length hR)
                  (k := pnatOfPos A.size hA) f (fun r => (A.rels R)[r.val] i) idx
                refine Eq.trans ?_ hcomp
                congr 1
                funext j
                exact (congrFun (hidx j) i).symm
              exact h.map_rel R _ hrel }
        map_minor := fun f π => by
          apply RelHom.ext
          funext a
          dsimp [polMinion]
          exact congrArg (fun x => h ((freeStructDomEquiv M hA).symm x))
            (M.minor_comp (k := pnatOfPos A.size hA) f a π).symm }⟩
    · rintro ⟨ξ⟩
      refine ⟨⟨fun x => (ξ.toFun (freeStructDomEquiv M hA x)).toFun id, ?_⟩⟩
      intro R t ht
      obtain ⟨hR, g, hg⟩ := (freeStruct_mem_rel_iff M hA R t).mp ht
      let hpoly := ξ.toFun g
      have hmat : (fun (i : Fin (sig.ar R)) (r : Fin (A.rels R).length) =>
          (A.rels R)[r.val] i) ∈ (A.toRelStruct.pow (pnatOfPos (A.rels R).length hR)).Rel R :=
        fun r => List.getElem_mem r.isLt
      have hres := hpoly.map_rel R _ hmat
      convert hres using 1
      funext i
      change (ξ.toFun (freeStructDomEquiv M hA (t i))).toFun id = _
      rw [hg i]
      exact congrFun (congrArg RelHom.toFun
        (ξ.map_minor (m := pnatOfPos A.size hA) g fun r => (A.rels R)[r.val] i)) id
  · have hA0 : A.size = 0 := by omega
    have h1 : HasHom (freeStruct M A) B :=
      ⟨⟨fun x => by simp only [freeStruct, hA, ↓reduceDIte] at x; exact x.elim,
        fun R t ht => by simp only [freeStruct, hA, ↓reduceDIte] at ht; exact False.elim ht⟩⟩
    have h2 : HasMinionHom M (polMinion A.toRelStruct B) :=
      ⟨{ toFun := fun {n} _ =>
          { toFun := fun a => (by have := (a ⟨0, n.pos⟩).isLt; omega : False).elim
            map_rel := fun R t _ =>
              (by have := (t ⟨0, (sig.ar R).pos⟩ ⟨0, n.pos⟩).isLt; omega : False).elim }
         map_minor := fun {_ m} _ _ => by
           apply RelHom.ext
           funext a
           exact (by have := (a ⟨0, m.pos⟩).isLt; omega : False).elim }⟩
    exact iff_of_true h1 h2

/-- **Theorem `th:algorithm_characterization`** (`main.tex:442-445`, BBKO21 & BGWZ20):
For `Q ∈ {AIP, BLP, BLP+AIP}` and any finite template `(A, B)`, the algorithm `Q` solves
`PCSP(A, B)` if and only if there is a minion homomorphism `M_Q → Pol(A, B)`. -/
theorem algSolves_iff_hasMinionHom {sig : RelSig} (Q : RelaxAlg) (T : FinTemplate sig) :
    AlgSolves Q T ↔
      HasMinionHom (relaxMinion Q) (polMinion T.left.toRelStruct T.right.toRelStruct) := by
  rw [← freeStruct_hasHom_iff_hasMinionHom, hasHom_iff_forall_finRelStruct]
  exact forall_congr' fun I => imp_congr_left (algAccepts_iff_hasHom_freeStruct Q T.left I)

/-! ### `Primcodable` Plain Encodings for Elements of `M_AIP`, `M_BLP`, and `Pol(A, B)` -/

/-- Sigma type of all elements of a minion across all positive arities. -/
abbrev Minion.Total (M : Minion) : Type _ := Σ n : ℕ+, M.Elem n


end Papers.arxiv_2504_04639
