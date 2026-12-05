module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.PauliWord
public import Mathlib.Data.ZMod.Basic

/-!
# Shared Carriers, Torus Indexing, and Minimally Gauged Operators

This module defines the canonical lattice, Hilbert-space, operator, projector, and Hamiltonian
carriers shared across the formalization of `arXiv:2512.21436v1`:

- Periodic $L_x \times L_y$ torus coordinates `TorusSite Lx Ly := ZMod Lx × ZMod Ly` and the
  $(L_x + L_y - 1)$-site boundary `BoundarySite Lx Ly` ($S = S^y \cup S^x$).
- Physical Hilbert space `physSpace Lx Ly := QubitSpace (Lx * Ly)` and minimally gauged
  extended Hilbert space `extSpace Lx Ly := QubitSpace (Lx * Ly + (Lx + Ly - 1))`, together
  with the isometric physical-sector embedding `ancKet0` and operator lift `physLift`.
- Xu–Moore Hamiltonian `xuMooreHam` (with the overall minus sign of Eq. (1)), minimally gauged
  extended Hamiltonian `extXuMooreHam` (following the un-negated convention of Eq. (S4)),
  subsystem symmetry operators `etaRow`, `etaCol`, projectors `projPlus`, `projEta`, and
  diagonal translation `transOneOne` / `extTransOneOne`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section TorusGeometry

/-- Finite periodic $L_x \times L_y$ torus lattice sites. -/
abbrev TorusSite (Lx Ly : ℕ) := ZMod Lx × ZMod Ly

/-- Boundary subsystem $S = S^y \cup S^x$ hosting the $(L_x + L_y - 1)$ ancilla sites. -/
abbrev BoundarySite (Lx Ly : ℕ) := {q : TorusSite Lx Ly // q.1 = 0 ∨ q.2 = 0}

/-- Equivalence `ZMod n ≃ Fin n` for nonzero `n`. -/
def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i.val : ZMod n)
  left_inv a := by simp
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

lemma zmodEquivFin_apply {n : ℕ} [NeZero n] (a : ZMod n) :
    zmodEquivFin n a = ⟨a.val, ZMod.val_lt a⟩ := by
  rfl

/-- Explicit equivalence `TorusSite Lx Ly ≃ Fin (Lx * Ly)`. -/
def bareIdxEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : TorusSite Lx Ly ≃ Fin (Lx * Ly) :=
  (Equiv.prodCongr (zmodEquivFin Lx) (zmodEquivFin Ly)).trans finProdFinEquiv

/-- Cardinality of `BoundarySite Lx Ly` is `Lx + Ly - 1`. -/
lemma card_boundarySite (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Fintype.card (BoundarySite Lx Ly) = Lx + Ly - 1 := by
  classical
  have hSx : Fintype.card {q : TorusSite Lx Ly // q.2 = 0} = Lx := by
    have e : {q : TorusSite Lx Ly // q.2 = 0} ≃ ZMod Lx :=
      ⟨fun q ↦ q.1.1, fun x ↦ ⟨(x, 0), rfl⟩,
        fun ⟨⟨x, y⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl hy.symm), fun _ ↦ rfl⟩
    rw [Fintype.card_congr e, ZMod.card]
  have hSy : Fintype.card {q : TorusSite Lx Ly // q.1 = 0 ∧ q.2 ≠ 0} = Ly - 1 := by
    have e : {q : TorusSite Lx Ly // q.1 = 0 ∧ q.2 ≠ 0} ≃ {y : ZMod Ly // y ≠ 0} :=
      ⟨fun q ↦ ⟨q.1.2, q.2.2⟩, fun y ↦ ⟨(0, y.1), ⟨rfl, y.2⟩⟩,
        fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext h.1.symm rfl), fun ⟨_, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr e]
    have hs := Fintype.card_subtype_compl (fun y : ZMod Ly ↦ y = 0)
    have h0 : Fintype.card {y : ZMod Ly // y = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
    rw [h0, ZMod.card] at hs
    exact hs
  have e : BoundarySite Lx Ly ≃
      {q : TorusSite Lx Ly // q.2 = 0} ⊕ {q : TorusSite Lx Ly // q.1 = 0 ∧ q.2 ≠ 0} :=
    ⟨fun ⟨q, hq⟩ ↦ if hy : q.2 = 0 then Sum.inl ⟨q, hy⟩ else
        Sum.inr ⟨q, hq.resolve_right hy, hy⟩,
      fun s ↦ match s with
        | Sum.inl ⟨q, hy⟩ => ⟨q, Or.inr hy⟩
        | Sum.inr ⟨q, hx, _⟩ => ⟨q, Or.inl hx⟩,
      fun ⟨q, hq⟩ ↦ by by_cases hy : q.2 = 0 <;> simp [hy],
      fun s ↦ match s with
        | Sum.inl ⟨q, hy⟩ => by simp [hy]
        | Sum.inr ⟨q, _, hy⟩ => by simp [hy]⟩
  rw [Fintype.card_congr e, Fintype.card_sum, hSx, hSy]
  have hLy := NeZero.pos Ly
  omega

/-- Canonical equivalence `BoundarySite Lx Ly ≃ Fin (Lx + Ly - 1)`. -/
noncomputable def boundaryEquivFin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    BoundarySite Lx Ly ≃ Fin (Lx + Ly - 1) :=
  Fintype.equivFinOfCardEq (card_boundarySite Lx Ly)

/-- Canonical equivalence `(TorusSite Lx Ly ⊕ BoundarySite Lx Ly) ≃
Fin (Lx * Ly + (Lx + Ly - 1))`. -/
noncomputable def extEquivFin (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (TorusSite Lx Ly ⊕ BoundarySite Lx Ly) ≃ Fin (Lx * Ly + (Lx + Ly - 1)) :=
  (Equiv.sumCongr (bareIdxEquiv Lx Ly) (boundaryEquivFin Lx Ly)).trans finSumFinEquiv

/-- Physical qubit index inside `Fin (Lx * Ly)`. -/
def bareIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) : Fin (Lx * Ly) :=
  bareIdxEquiv Lx Ly q

lemma bareIdx_def {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    bareIdx q = bareIdxEquiv Lx Ly q := by rfl

@[simp]
lemma bareIdx_symm_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (k : Fin (Lx * Ly)) :
    bareIdx ((bareIdxEquiv Lx Ly).symm k) = k := by
  simp [bareIdx_def]

lemma bareIdx_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (bareIdx (Lx := Lx) (Ly := Ly)) :=
  (bareIdxEquiv Lx Ly).injective

@[simp]
lemma bareIdx_inj {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {q₁ q₂ : TorusSite Lx Ly} :
    bareIdx q₁ = bareIdx q₂ ↔ q₁ = q₂ :=
  (bareIdxEquiv Lx Ly).injective.eq_iff

/-- Physical qubit index inside the enlarged torus Hilbert space. -/
noncomputable def physIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    Fin (Lx * Ly + (Lx + Ly - 1)) :=
  extEquivFin Lx Ly (Sum.inl q)

/-- Ancilla qubit index inside the enlarged torus Hilbert space. -/
noncomputable def ancIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (s : BoundarySite Lx Ly) :
    Fin (Lx * Ly + (Lx + Ly - 1)) :=
  extEquivFin Lx Ly (Sum.inr s)

lemma physIdx_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (physIdx (Lx := Lx) (Ly := Ly)) :=
  (extEquivFin Lx Ly).injective.comp Sum.inl_injective

lemma ancIdx_injective (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (ancIdx (Lx := Lx) (Ly := Ly)) :=
  (extEquivFin Lx Ly).injective.comp Sum.inr_injective

@[simp]
lemma physIdx_inj {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {q₁ q₂ : TorusSite Lx Ly} :
    physIdx q₁ = physIdx q₂ ↔ q₁ = q₂ :=
  (physIdx_injective Lx Ly).eq_iff

@[simp]
lemma ancIdx_inj {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {s₁ s₂ : BoundarySite Lx Ly} :
    ancIdx s₁ = ancIdx s₂ ↔ s₁ = s₂ :=
  (ancIdx_injective Lx Ly).eq_iff

@[simp]
lemma physIdx_ne_ancIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (q : TorusSite Lx Ly) (s : BoundarySite Lx Ly) : physIdx q ≠ ancIdx s := by
  intro h
  have := (extEquivFin Lx Ly).injective h
  cases this

@[simp]
lemma ancIdx_ne_physIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (s : BoundarySite Lx Ly) (q : TorusSite Lx Ly) : ancIdx s ≠ physIdx q :=
  (physIdx_ne_ancIdx q s).symm

/-- Physical torus Hilbert space $\mathcal{H}_{\sf XM} = \mathrm{QubitSpace}(L_x L_y)$. -/
abbrev physSpace (Lx Ly : ℕ) := QubitSpace (Lx * Ly)

/-- Minimally gauged enlarged torus Hilbert space $\tilde{\mathcal{H}}_{\sf XM}$. -/
abbrev extSpace (Lx Ly : ℕ) := QubitSpace (Lx * Ly + (Lx + Ly - 1))

end TorusGeometry

section OperatorsAndHamiltonians

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]

/-- Four corner coordinates $\{q, q+\hat x, q+\hat y, q+\hat x+\hat y\}$ of plaquette `q`. -/
def plaquetteCorners (q : TorusSite Lx Ly) : Finset (TorusSite Lx Ly) :=
  {q, q + (1, 0), q + (0, 1), q + (1, 1)}

omit [NeZero Lx] [NeZero Ly] in
lemma plaquetteCorners_def (q : TorusSite Lx Ly) :
    plaquetteCorners q = {q, q + (1, 0), q + (0, 1), q + (1, 1)} := by
  rfl

omit [NeZero Lx] [NeZero Ly] in
lemma mem_plaquetteCorners {q p : TorusSite Lx Ly} :
    p ∈ plaquetteCorners q ↔ p = q ∨ p = q + (1, 0) ∨ p = q + (0, 1) ∨ p = q + (1, 1) := by
  simp [plaquetteCorners_def]

/-- Single-site Pauli-$X_q$ on `physSpace Lx Ly`. -/
def physX (q : TorusSite Lx Ly) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliXOp (bareIdx q)

/-- Single-site Pauli-$Z_q$ on `physSpace Lx Ly`. -/
def physZ (q : TorusSite Lx Ly) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliZOp (bareIdx q)

lemma physX_def (q : TorusSite Lx Ly) : physX q = pauliXOp (bareIdx q) := by rfl
lemma physZ_def (q : TorusSite Lx Ly) : physZ q = pauliZOp (bareIdx q) := by rfl

/-- Bare plaquette operator $B_q = Z_q Z_{q+\hat x} Z_{q+\hat y} Z_{q+\hat x+\hat y}$ on
`physSpace Lx Ly`. -/
def barePlaquette (q : TorusSite Lx Ly) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliZProd ((plaquetteCorners q).image bareIdx)

lemma barePlaquette_def (q : TorusSite Lx Ly) :
    barePlaquette q = pauliZProd ((plaquetteCorners q).image bareIdx) := by
  rfl

lemma barePlaquette_eq_mul (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (q : TorusSite Lx Ly) :
    barePlaquette q = physZ q * physZ (q + (1, 0)) * physZ (q + (0, 1)) * physZ (q + (1, 1)) := by
  have hx1 : (1 : ZMod Lx) ≠ 0 := by
    intro h
    have := congr_arg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  have hy1 : (1 : ZMod Ly) ≠ 0 := by
    intro h
    have := congr_arg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  rw [barePlaquette_def, plaquetteCorners_def, Finset.image_insert, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton]
  have hstep : ∀ (a : Fin (Lx * Ly)) (s : Finset (Fin (Lx * Ly))), a ∉ s →
      pauliZProd (insert a s) = pauliZOp a * pauliZProd s := by
    intro a s ha
    have hs : symmDiff {a} s = insert a s := by
      ext k; by_cases hk : k = a <;> simp [Finset.mem_symmDiff, hk, ha]
    rw [← hs, ← pauliZProd_mul, pauliZProd_singleton]
  have hn1 : bareIdx q ∉ ({bareIdx (q + (1, 0)), bareIdx (q + (0, 1)),
      bareIdx (q + (1, 1))} : Finset (Fin (Lx * Ly))) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, bareIdx_inj] at h
    rcases h with h | h | h
    · exact hx1 (by simpa using congr_arg Prod.fst h.symm)
    · exact hy1 (by simpa using congr_arg Prod.snd h.symm)
    · exact hx1 (by simpa using congr_arg Prod.fst h.symm)
  have hn2 : bareIdx (q + (1, 0)) ∉ ({bareIdx (q + (0, 1)),
      bareIdx (q + (1, 1))} : Finset (Fin (Lx * Ly))) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, bareIdx_inj] at h
    rcases h with h | h
    · exact hx1 (by simpa using congr_arg Prod.fst h)
    · exact hy1 (by simpa using congr_arg Prod.snd h.symm)
  have hn3 : bareIdx (q + (0, 1)) ∉ ({bareIdx (q + (1, 1))} : Finset (Fin (Lx * Ly))) := by
    intro h
    have h' : q + (0, 1) = q + (1, 1) := by simpa using h
    exact hx1 (by simpa using congr_arg Prod.fst h'.symm)
  rw [hstep _ _ hn1, hstep _ _ hn2, hstep _ _ hn3, pauliZProd_singleton]
  simp only [physZ_def, mul_assoc]

/-- Row subsystem symmetry generator $\hat\eta^{\mathrm{row}}_j = \prod_i X_{(i,j)}$ on
`physSpace Lx Ly`. -/
def etaRow (j : ZMod Ly) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliXProd (Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j)))

/-- Column subsystem symmetry generator $\hat\eta^{\mathrm{col}}_i = \prod_j X_{(i,j)}$ on
`physSpace Lx Ly`. -/
def etaCol (i : ZMod Lx) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliXProd (Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j)))

lemma etaRow_def (j : ZMod Ly) :
    etaRow (Lx := Lx) j = pauliXProd (Finset.univ.image (fun i : ZMod Lx ↦ bareIdx (i, j))) := by
  rfl

lemma etaCol_def (i : ZMod Lx) :
    etaCol (Ly := Ly) i = pauliXProd (Finset.univ.image (fun j : ZMod Ly ↦ bareIdx (i, j))) := by
  rfl

/-- Bare Xu–Moore Hamiltonian $H_{\sf XM}[g] = -\sum_q (g^{-1} B_q + g X_q)$ on `physSpace`. -/
noncomputable def xuMooreHam (g : ℝ) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  - ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • barePlaquette q + (g : ℂ) • physX q)

lemma xuMooreHam_def (g : ℝ) :
    xuMooreHam (Lx := Lx) (Ly := Ly) g =
      - ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • barePlaquette q + (g : ℂ) • physX q) := by
  rfl

/-- Single-site Pauli-$X_q$ on `extSpace Lx Ly`. -/
noncomputable def extX (q : TorusSite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliXOp (physIdx q)

/-- Single-site Pauli-$Z_q$ on `extSpace Lx Ly`. -/
noncomputable def extZ (q : TorusSite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliZOp (physIdx q)

/-- Boundary ancilla Pauli-$X_{\bar s}$ on `extSpace Lx Ly`. -/
noncomputable def ancX (s : BoundarySite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliXOp (ancIdx s)

/-- Boundary ancilla Pauli-$Z_{\bar s}$ on `extSpace Lx Ly`. -/
noncomputable def ancZ (s : BoundarySite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliZOp (ancIdx s)

lemma extX_def (q : TorusSite Lx Ly) : extX q = pauliXOp (physIdx q) := by rfl
lemma extZ_def (q : TorusSite Lx Ly) : extZ q = pauliZOp (physIdx q) := by rfl
lemma ancX_def (s : BoundarySite Lx Ly) : ancX s = pauliXOp (ancIdx s) := by rfl
lemma ancZ_def (s : BoundarySite Lx Ly) : ancZ s = pauliZOp (ancIdx s) := by rfl

/-- Ancilla $\sigma^z_q$ if $q \in S$ else $1$ on `extSpace Lx Ly`. -/
noncomputable def ancZOpt (q : TorusSite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  if h : q.1 = 0 ∨ q.2 = 0 then ancZ ⟨q, h⟩ else 1

lemma ancZOpt_def (q : TorusSite Lx Ly) :
    ancZOpt q = if h : q.1 = 0 ∨ q.2 = 0 then ancZ ⟨q, h⟩ else 1 := by rfl

lemma ancZOpt_of_mem {q : TorusSite Lx Ly} (h : q.1 = 0 ∨ q.2 = 0) :
    ancZOpt q = ancZ ⟨q, h⟩ := by
  simp [ancZOpt_def, h]

lemma ancZOpt_of_notMem {q : TorusSite Lx Ly} (h : ¬ (q.1 = 0 ∨ q.2 = 0)) :
    ancZOpt q = 1 := by
  simp [ancZOpt_def, h]

/-- Finset of qubits forming $B_q^{\mathrm{bare}}$ in `extSpace Lx Ly`. -/
noncomputable def extBarePlaqSupport (q : TorusSite Lx Ly) :
    Finset (Fin (Lx * Ly + (Lx + Ly - 1))) :=
  (plaquetteCorners q).image physIdx

lemma extBarePlaqSupport_def (q : TorusSite Lx Ly) :
    extBarePlaqSupport q = (plaquetteCorners q).image physIdx := by rfl

/-- Finset of qubits forming the minimally gauged plaquette $\tilde B_q$ in `extSpace Lx Ly`. -/
noncomputable def extPlaqSupport (q : TorusSite Lx Ly) :
    Finset (Fin (Lx * Ly + (Lx + Ly - 1))) :=
  if h : q.1 = 0 ∨ q.2 = 0 then insert (ancIdx ⟨q, h⟩) (extBarePlaqSupport q)
  else extBarePlaqSupport q

lemma extPlaqSupport_def (q : TorusSite Lx Ly) :
    extPlaqSupport q =
      if h : q.1 = 0 ∨ q.2 = 0 then insert (ancIdx ⟨q, h⟩) (extBarePlaqSupport q)
      else extBarePlaqSupport q := by rfl

lemma extPlaqSupport_of_mem {q : TorusSite Lx Ly} (h : q.1 = 0 ∨ q.2 = 0) :
    extPlaqSupport q = insert (ancIdx ⟨q, h⟩) (extBarePlaqSupport q) := by
  simp [extPlaqSupport_def, h]

lemma extPlaqSupport_of_notMem {q : TorusSite Lx Ly} (h : ¬ (q.1 = 0 ∨ q.2 = 0)) :
    extPlaqSupport q = extBarePlaqSupport q := by
  simp [extPlaqSupport_def, h]

/-- Bare plaquette operator $B_q$ embedded into `extSpace Lx Ly`. -/
noncomputable def extBarePlaquette (q : TorusSite Lx Ly) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliZProd (extBarePlaqSupport q)

/-- Minimally gauged plaquette $\tilde B_q$ ($= B_q \sigma^z_q$ for $q \in S$, else $B_q$). -/
noncomputable def extPlaquette (q : TorusSite Lx Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliZProd (extPlaqSupport q)

lemma extBarePlaquette_def (q : TorusSite Lx Ly) :
    extBarePlaquette q = pauliZProd (extBarePlaqSupport q) := by rfl

lemma extPlaquette_def (q : TorusSite Lx Ly) :
    extPlaquette q = pauliZProd (extPlaqSupport q) := by rfl

lemma extPlaquette_eq_mul_ancZOpt (q : TorusSite Lx Ly) :
    extPlaquette q = extBarePlaquette q * ancZOpt q := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · simp only [extPlaquette_def, extPlaqSupport, extBarePlaquette_def, ancZOpt, h, ↓reduceDIte,
      ancZ_def]
    have hnot : ancIdx (⟨q, h⟩ : BoundarySite Lx Ly) ∉ extBarePlaqSupport q := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨p, _, hp⟩
      exact ancIdx_ne_physIdx ⟨q, h⟩ p hp.symm
    have hsym : symmDiff (extBarePlaqSupport q) {ancIdx ⟨q, h⟩} =
        insert (ancIdx ⟨q, h⟩) (extBarePlaqSupport q) := by
      ext k; by_cases hk : k = ancIdx ⟨q, h⟩ <;> simp [Finset.mem_symmDiff, hk, hnot]
    rw [← hsym, ← pauliZProd_mul, pauliZProd_singleton]
  · simp [extPlaquette_def, extPlaqSupport, extBarePlaquette_def, ancZOpt, h]

/-- Row symmetry $\hat\eta^{\mathrm{row}}_j$ on `extSpace Lx Ly`. -/
noncomputable def extEtaRow (j : ZMod Ly) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliXProd (Finset.univ.image (fun i : ZMod Lx ↦ physIdx (i, j)))

/-- Column symmetry $\hat\eta^{\mathrm{col}}_i$ on `extSpace Lx Ly`. -/
noncomputable def extEtaCol (i : ZMod Lx) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  pauliXProd (Finset.univ.image (fun j : ZMod Ly ↦ physIdx (i, j)))

lemma extEtaRow_def (j : ZMod Ly) :
    extEtaRow (Lx := Lx) j =
      pauliXProd (Finset.univ.image (fun i : ZMod Lx ↦ physIdx (i, j))) := by
  rfl

lemma extEtaCol_def (i : ZMod Lx) :
    extEtaCol (Ly := Ly) i =
      pauliXProd (Finset.univ.image (fun j : ZMod Ly ↦ physIdx (i, j))) := by
  rfl

lemma extEtaRow_comm (j₁ j₂ : ZMod Ly) :
    Commute (extEtaRow (Lx := Lx) j₁) (extEtaRow (Lx := Lx) j₂) :=
  pauliXProd_comm _ _

lemma extEtaCol_comm (i₁ i₂ : ZMod Lx) :
    Commute (extEtaCol (Ly := Ly) i₁) (extEtaCol (Ly := Ly) i₂) :=
  pauliXProd_comm _ _

/-- Minimally gauged Xu–Moore Hamiltonian $\tilde H_{\sf XM}[g]$ on `extSpace Lx Ly`.
Follows the positive-sign convention of Eq. (S4) in `NEW-PRL.tex` (differing by an overall
minus sign from Eq. (1)); `extXuMooreHam_mul_projPlus` connects it to `xuMooreHam`. -/
noncomputable def extXuMooreHam (g : ℝ) : extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q)

lemma extXuMooreHam_def (g : ℝ) :
    extXuMooreHam (Lx := Lx) (Ly := Ly) g =
      ∑ q : TorusSite Lx Ly, ((g⁻¹ : ℂ) • extPlaquette q + (g : ℂ) • extX q) := by
  rfl

end OperatorsAndHamiltonians

section ProjectionsAndLifting

/-- Ancilla $|0\rangle$-projection $\widehat P_+ = \prod_{a \in S} \frac{1 + \sigma^z_a}{2}$. -/
noncomputable def projPlus (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  diagBasisOp (fun x ↦ if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then 1 else 0)

lemma projPlus_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    projPlus Lx Ly =
      diagBasisOp (fun x ↦ if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then 1 else 0) := by
  rfl

@[simp, grind =]
lemma projPlus_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) (ψ : extSpace Lx Ly) :
    (projPlus Lx Ly ψ).ofLp x =
      if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then ψ.ofLp x else 0 := by
  rw [projPlus_def, diagBasisOp_apply]
  split_ifs with h <;> simp

private lemma pauliZPlusProjector_commute {n : ℕ} (i j : Fin n) :
    Commute (pauliZPlusProjector i) (pauliZPlusProjector j) := by
  change pauliZPlusProjector i * pauliZPlusProjector j =
    pauliZPlusProjector j * pauliZPlusProjector i
  simp only [Module.End.mul_eq_comp]
  exact pauliZPlusProjector_comm i j

theorem projPlus_eq_prod (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    projPlus Lx Ly = Finset.univ.noncommProd (fun s : BoundarySite Lx Ly ↦
      pauliZPlusProjector (ancIdx s)) (fun s₁ _ s₂ _ _ ↦ by
        change pauliZPlusProjector (ancIdx s₁) * pauliZPlusProjector (ancIdx s₂) =
          pauliZPlusProjector (ancIdx s₂) * pauliZPlusProjector (ancIdx s₁)
        simp only [Module.End.mul_eq_comp]
        exact pauliZPlusProjector_comm _ _) := by
  classical
  have hprod : ∀ (S : Finset (BoundarySite Lx Ly))
      (hcomm : (↑S : Set (BoundarySite Lx Ly)).Pairwise
        (Function.onFun Commute (fun s ↦ pauliZPlusProjector (ancIdx s))))
      (ψ : extSpace Lx Ly) (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool),
      ((S.noncommProd (fun s ↦ pauliZPlusProjector (ancIdx s)) hcomm) ψ).ofLp x =
        if ∀ s ∈ S, x (ancIdx s) = false then ψ.ofLp x else 0 := by
    intro S hcomm ψ x
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.noncommProd_empty]
        simp
    | insert a S ha ih =>
        rw [Finset.noncommProd_insert_of_notMem S a _ hcomm ha, mul_apply_eq_comp,
          pauliZPlusProjector_apply, ih]
        by_cases hxa : x (ancIdx a) = false
        · simp [hxa]
        · have hxat : x (ancIdx a) = true := Bool.eq_true_of_not_eq_false hxa
          simp only [hxat, ↓reduceIte]
          symm
          rw [ite_eq_right_iff]
          intro hall
          exact absurd (hall a (Finset.mem_insert_self a S)) hxa
  ext ψ x
  rw [projPlus_apply]
  have h := hprod Finset.univ
    (fun s₁ _ s₂ _ _ ↦ by
      change pauliZPlusProjector (ancIdx s₁) * pauliZPlusProjector (ancIdx s₂) =
        pauliZPlusProjector (ancIdx s₂) * pauliZPlusProjector (ancIdx s₁)
      simp only [Module.End.mul_eq_comp]
      exact pauliZPlusProjector_comm _ _) ψ x
  simpa using h.symm

lemma isStarProjection_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    IsStarProjection (projPlus Lx Ly) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection, LinearMap.isSymmetricProjection_iff]
  refine ⟨?_, isSymmetric_diagBasisOp _⟩
  ext ψ x
  change (projPlus Lx Ly (projPlus Lx Ly ψ)).ofLp x = (projPlus Lx Ly ψ).ofLp x
  rw [projPlus_apply, projPlus_apply]
  split_ifs with h <;> simp

lemma ancZ_mul_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (s : BoundarySite Lx Ly) :
    ancZ s * projPlus Lx Ly = projPlus Lx Ly := by
  ext ψ x
  change (ancZ s (projPlus Lx Ly ψ)).ofLp x = (projPlus Lx Ly ψ).ofLp x
  rw [ancZ_def, pauliZOp_apply, projPlus_apply]
  split_ifs with h
  · simp [h s]
  · simp only [mul_zero]

lemma projPlus_mul_ancZ {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (s : BoundarySite Lx Ly) :
    projPlus Lx Ly * ancZ s = projPlus Lx Ly := by
  ext ψ x
  change (projPlus Lx Ly (ancZ s ψ)).ofLp x = (projPlus Lx Ly ψ).ofLp x
  rw [projPlus_apply, projPlus_apply, ancZ_def, pauliZOp_apply]
  split_ifs with h
  · simp [h s]
  · rfl

lemma ancZOpt_mul_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    ancZOpt q * projPlus Lx Ly = projPlus Lx Ly := by
  by_cases h : q.1 = 0 ∨ q.2 = 0
  · simp [ancZOpt, h, ancZ_mul_projPlus]
  · simp [ancZOpt, h]

lemma extPlaquette_mul_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    extPlaquette q * projPlus Lx Ly = extBarePlaquette q * projPlus Lx Ly := by
  rw [extPlaquette_eq_mul_ancZOpt, mul_assoc, ancZOpt_mul_projPlus]

/-- Diagonal $(1,1)$ lattice translation permutation on physical torus sites. -/
def transOneOneEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Equiv.Perm (Fin (Lx * Ly)) :=
  (bareIdxEquiv Lx Ly).symm.trans
    ((Equiv.addRight ((1 : ZMod Lx), (1 : ZMod Ly))).trans (bareIdxEquiv Lx Ly))

/-- Diagonal $(1,1)$ lattice translation operator $T_{(1,1)}$ on `physSpace Lx Ly`. -/
def transOneOne (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ transOneOneEquiv Lx Ly))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transOneOne_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (ψ : physSpace Lx Ly) (x : Fin (Lx * Ly) → Bool) :
    (transOneOne Lx Ly ψ).ofLp x = ψ.ofLp (x ∘ transOneOneEquiv Lx Ly) := by
  rfl

@[simp]
lemma transOneOneEquiv_bareIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    transOneOneEquiv Lx Ly (bareIdx q) = bareIdx (q + (1, 1)) := by
  simp [transOneOneEquiv, bareIdx]

@[simp]
lemma transOneOneEquiv_symm_bareIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    (transOneOneEquiv Lx Ly).symm (bareIdx q) = bareIdx (q - (1, 1)) := by
  have h : transOneOneEquiv Lx Ly (bareIdx (q - (1, 1))) = bareIdx q := by
    rw [transOneOneEquiv_bareIdx, sub_add_cancel]
  exact (transOneOneEquiv Lx Ly).symm_apply_eq.mpr h.symm

/-- Diagonal $(1,1)$ lattice translation permutation on `extSpace Lx Ly` fixing ancillas. -/
noncomputable def extTransOneOneEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Equiv.Perm (Fin (Lx * Ly + (Lx + Ly - 1))) :=
  (extEquivFin Lx Ly).symm.trans
    ((Equiv.sumCongr (Equiv.addRight ((1 : ZMod Lx), (1 : ZMod Ly))) (Equiv.refl _)).trans
      (extEquivFin Lx Ly))

/-- Diagonal $(1,1)$ lattice translation operator $T_{(1,1)}$ on `extSpace Lx Ly`. -/
noncomputable def extTransOneOne (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ extTransOneOneEquiv Lx Ly))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma extTransOneOne_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ψ : extSpace Lx Ly)
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    (extTransOneOne Lx Ly ψ).ofLp x = ψ.ofLp (x ∘ extTransOneOneEquiv Lx Ly) := by
  rfl

@[simp]
lemma extTransOneOneEquiv_physIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    extTransOneOneEquiv Lx Ly (physIdx q) = physIdx (q + (1, 1)) := by
  simp [extTransOneOneEquiv, physIdx]

@[simp]
lemma extTransOneOneEquiv_ancIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (s : BoundarySite Lx Ly) :
    extTransOneOneEquiv Lx Ly (ancIdx s) = ancIdx s := by
  simp [extTransOneOneEquiv, ancIdx]

@[simp]
lemma extTransOneOneEquiv_symm_physIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (q : TorusSite Lx Ly) :
    (extTransOneOneEquiv Lx Ly).symm (physIdx q) = physIdx (q - (1, 1)) := by
  have h : extTransOneOneEquiv Lx Ly (physIdx (q - (1, 1))) = physIdx q := by
    rw [extTransOneOneEquiv_physIdx, sub_add_cancel]
  exact (extTransOneOneEquiv Lx Ly).symm_apply_eq.mpr h.symm

@[simp]
lemma extTransOneOneEquiv_symm_ancIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (s : BoundarySite Lx Ly) :
    (extTransOneOneEquiv Lx Ly).symm (ancIdx s) = ancIdx s := by
  exact (extTransOneOneEquiv Lx Ly).symm_apply_eq.mpr (extTransOneOneEquiv_ancIdx s).symm

/-- Symmetry projector $\widehat P_\eta$ onto the $\hat\eta^{\mathrm{row}}_j = +1$,
$\hat\eta^{\mathrm{col}}_i = +1$ physical symmetry sector. -/
noncomputable def projEta (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly :=
  (Finset.univ.noncommProd (fun j : ZMod Ly ↦ (1 / 2 : ℂ) • (1 + extEtaRow j))
    (fun j₁ _ j₂ _ _ ↦ commute_half_one_add (extEtaRow_comm j₁ j₂))) *
  (Finset.univ.noncommProd (fun i : ZMod Lx ↦ (1 / 2 : ℂ) • (1 + extEtaCol i))
    (fun i₁ _ i₂ _ _ ↦ commute_half_one_add (extEtaCol_comm i₁ i₂)))

lemma projEta_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    projEta Lx Ly =
      (Finset.univ.noncommProd (fun j : ZMod Ly ↦ (1 / 2 : ℂ) • (1 + extEtaRow j))
        (fun j₁ _ j₂ _ _ ↦ commute_half_one_add (extEtaRow_comm j₁ j₂))) *
      (Finset.univ.noncommProd (fun i : ZMod Lx ↦ (1 / 2 : ℂ) • (1 + extEtaCol i))
        (fun i₁ _ i₂ _ _ ↦ commute_half_one_add (extEtaCol_comm i₁ i₂))) := by
  rfl

private noncomputable def extBitEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) ≃
      ((Fin (Lx * Ly) → Bool) × (BoundarySite Lx Ly → Bool)) where
  toFun x := (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)), fun s ↦ x (ancIdx s))
  invFun p k := match (extEquivFin Lx Ly).symm k with
    | Sum.inl q => p.1 (bareIdx q)
    | Sum.inr s => p.2 s
  left_inv x := by
    ext k
    have hk := (extEquivFin Lx Ly).apply_symm_apply k
    rcases h : (extEquivFin Lx Ly).symm k with q | s
    · have hq : physIdx q = k := by simpa [physIdx, h] using hk
      simp [h, bareIdx, hq]
    · have hs : ancIdx s = k := by simpa [ancIdx, h] using hk
      simp [h, hs]
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [physIdx, bareIdx])
    (funext fun s ↦ by simp [ancIdx])

/-- Splicing a physical bitstring `yp` with the ancilla bits of an extended bitstring `x`. -/
noncomputable def splicePhysAnc {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) (yp : Fin (Lx * Ly) → Bool) :
    Fin (Lx * Ly + (Lx + Ly - 1)) → Bool :=
  fun k ↦ match (extEquivFin Lx Ly).symm k with
    | Sum.inl q => yp (bareIdx q)
    | Sum.inr s => x (ancIdx s)

private lemma splicePhysAnc_physIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool)
    (yp : Fin (Lx * Ly) → Bool) (q : TorusSite Lx Ly) :
    splicePhysAnc x yp (physIdx q) = yp (bareIdx q) := by
  simp [splicePhysAnc, physIdx]

private lemma splicePhysAnc_ancIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool)
    (yp : Fin (Lx * Ly) → Bool) (s : BoundarySite Lx Ly) :
    splicePhysAnc x yp (ancIdx s) = x (ancIdx s) := by
  simp [splicePhysAnc, ancIdx]

private lemma splicePhysAnc_self {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    splicePhysAnc x (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) = x := by
  ext k
  have hk := (extEquivFin Lx Ly).apply_symm_apply k
  rcases h : (extEquivFin Lx Ly).symm k with q | s
  · have hq : physIdx q = k := by simpa [physIdx, h] using hk
    simp [splicePhysAnc, h, bareIdx, hq]
  · have hs : ancIdx s = k := by simpa [ancIdx, h] using hk
    simp [splicePhysAnc, h, hs]

/-- Embedding a `physSpace` linear operator into `extSpace` (acting trivially on ancillas). -/
noncomputable def physLiftFun {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :
    extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    (T (WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)))).ofLp
      (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))))
  map_add' ψ φ := by
    apply PiLp.ext; intro x
    have hslice : (WithLp.toLp 2 (fun yp ↦ (ψ + φ).ofLp (splicePhysAnc x yp)) : physSpace Lx Ly) =
        WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)) +
        WithLp.toLp 2 (fun yp ↦ φ.ofLp (splicePhysAnc x yp)) := rfl
    change (T (WithLp.toLp 2 (fun yp ↦ (ψ + φ).ofLp (splicePhysAnc x yp)))).ofLp _ = _
    rw [hslice, map_add]
    rfl
  map_smul' c ψ := by
    apply PiLp.ext; intro x
    have hslice : (WithLp.toLp 2 (fun yp ↦ (c • ψ).ofLp (splicePhysAnc x yp)) : physSpace Lx Ly) =
        c • WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)) := rfl
    change (T (WithLp.toLp 2 (fun yp ↦ (c • ψ).ofLp (splicePhysAnc x yp)))).ofLp _ = _
    rw [hslice, map_smul]
    rfl

@[simp, grind =]
lemma physLiftFun_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) (ψ : extSpace Lx Ly)
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    (physLiftFun T ψ).ofLp x =
      (T (WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)))).ofLp
        (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) := by
  rfl

private lemma splicePhysAnc_splicePhysAnc {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool)
    (yp zp : Fin (Lx * Ly) → Bool) :
    splicePhysAnc (splicePhysAnc x yp) zp = splicePhysAnc x zp := by
  ext k
  rcases h : (extEquivFin Lx Ly).symm k with q | s
  · simp [splicePhysAnc, h]
  · simp [splicePhysAnc, h, ancIdx]

/-- Canonical unital star-algebra embedding
`(physSpace →ₗ[ℂ] physSpace) →⋆ₐ[ℂ] (extSpace →ₗ[ℂ] extSpace)` acting trivially on ancillas. -/
noncomputable def physLift (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) →⋆ₐ[ℂ] (extSpace Lx Ly →ₗ[ℂ] extSpace Lx Ly) where
  toFun := physLiftFun
  map_one' := by
    ext ψ x
    change (WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)) : physSpace Lx Ly).ofLp _ =
      ψ.ofLp x
    simp [splicePhysAnc_self]
  map_mul' S T := by
    ext ψ x
    change (S (T (WithLp.toLp 2 fun yp ↦ ψ.ofLp (splicePhysAnc x yp)))).ofLp
        (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) =
      (S (WithLp.toLp 2 fun yp ↦
        (T (WithLp.toLp 2 fun zp ↦ ψ.ofLp (splicePhysAnc (splicePhysAnc x yp) zp))).ofLp
          (fun i ↦ splicePhysAnc x yp (physIdx ((bareIdxEquiv Lx Ly).symm i))))).ofLp
        (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)))
    have hslice : (T (WithLp.toLp 2 fun yp ↦ ψ.ofLp (splicePhysAnc x yp))) =
        WithLp.toLp 2 fun yp ↦
          (T (WithLp.toLp 2 fun zp ↦ ψ.ofLp (splicePhysAnc (splicePhysAnc x yp) zp))).ofLp
            (fun i ↦ splicePhysAnc x yp (physIdx ((bareIdxEquiv Lx Ly).symm i))) := by
      apply PiLp.ext; intro yp
      have hfun : (fun zp ↦ ψ.ofLp (splicePhysAnc (splicePhysAnc x yp) zp)) =
          (fun zp ↦ ψ.ofLp (splicePhysAnc x zp)) := by
        ext zp; rw [splicePhysAnc_splicePhysAnc]
      have hcoord :
          (fun i ↦ splicePhysAnc x yp (physIdx ((bareIdxEquiv Lx Ly).symm i))) = yp := by
        ext i; simp [splicePhysAnc_physIdx, bareIdx]
      change (T (WithLp.toLp 2 fun yp ↦ ψ.ofLp (splicePhysAnc x yp))).ofLp yp =
        (T (WithLp.toLp 2 fun zp ↦ ψ.ofLp (splicePhysAnc (splicePhysAnc x yp) zp))).ofLp
          (fun i ↦ splicePhysAnc x yp (physIdx ((bareIdxEquiv Lx Ly).symm i)))
      rw [hfun, hcoord]
    rw [hslice]
  map_zero' := by ext ψ x; simp
  map_add' S T := by ext ψ x; simp
  commutes' c := by
    ext ψ x
    simp [Algebra.algebraMap_eq_smul_one, splicePhysAnc_self]
  map_star' T := by
    classical
    rw [LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, LinearMap.eq_adjoint_iff]
    intro ψ φ
    let e := extBitEquiv Lx Ly
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    have hsumL :
        (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
          φ.ofLp x * starRingEnd ℂ ((physLiftFun T.adjoint ψ).ofLp x)) =
        ∑ p : (Fin (Lx * Ly) → Bool) × (BoundarySite Lx Ly → Bool),
          φ.ofLp (e.symm p) * starRingEnd ℂ ((physLiftFun T.adjoint ψ).ofLp (e.symm p)) :=
      (e.symm.sum_comp _).symm
    have hsumR :
        (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
          (physLiftFun T φ).ofLp x * starRingEnd ℂ (ψ.ofLp x)) =
        ∑ p : (Fin (Lx * Ly) → Bool) × (BoundarySite Lx Ly → Bool),
          (physLiftFun T φ).ofLp (e.symm p) * starRingEnd ℂ (ψ.ofLp (e.symm p)) :=
      (e.symm.sum_comp _).symm
    change (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
        φ.ofLp x * starRingEnd ℂ ((physLiftFun T.adjoint ψ).ofLp x)) =
      ∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
        (physLiftFun T φ).ofLp x * starRingEnd ℂ (ψ.ofLp x)
    rw [hsumL, hsumR, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun xa _ ↦ ?_
    let ψa : physSpace Lx Ly := WithLp.toLp 2 (fun yp ↦ ψ.ofLp (e.symm (yp, xa)))
    let φa : physSpace Lx Ly := WithLp.toLp 2 (fun yp ↦ φ.ofLp (e.symm (yp, xa)))
    have hinner' : @inner ℂ (physSpace Lx Ly) _ (T.adjoint ψa) φa =
        @inner ℂ (physSpace Lx Ly) _ ψa (T φa) :=
      LinearMap.adjoint_inner_left T φa ψa
    simp only [PiLp.inner_apply, RCLike.inner_apply] at hinner'
    have hcoord : ∀ xp : Fin (Lx * Ly) → Bool,
        (fun i ↦ (e.symm (xp, xa)) (physIdx ((bareIdxEquiv Lx Ly).symm i))) = xp := fun xp ↦ by
      ext i
      change (match (extEquivFin Lx Ly).symm (physIdx ((bareIdxEquiv Lx Ly).symm i)) with
        | Sum.inl q => xp (bareIdx q)
        | Sum.inr s => xa s) = xp i
      simp [physIdx, bareIdx]
    have hmatch : ∀ xp yp : Fin (Lx * Ly) → Bool,
        splicePhysAnc (e.symm (xp, xa)) yp = e.symm (yp, xa) := fun xp yp ↦ by
      ext k
      rcases h : (extEquivFin Lx Ly).symm k with q | s
      · simp [splicePhysAnc, e, extBitEquiv, h]
      · simp [splicePhysAnc, e, extBitEquiv, h, ancIdx]
    have hlhs : ∀ xp : Fin (Lx * Ly) → Bool,
        (T.adjoint ψa).ofLp xp =
          ((physLiftFun T.adjoint) ψ).ofLp (e.symm (xp, xa)) := fun xp ↦ by
      rw [physLiftFun_apply, hcoord xp]
      have hslice : (WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc (e.symm (xp, xa)) yp)) :
          physSpace Lx Ly) = ψa := by
        apply PiLp.ext; intro yp
        change ψ.ofLp (splicePhysAnc (e.symm (xp, xa)) yp) = ψ.ofLp (e.symm (yp, xa))
        rw [hmatch xp yp]
      rw [hslice]
    have hrhs : ∀ xp : Fin (Lx * Ly) → Bool,
        (T φa).ofLp xp = ((physLiftFun T) φ).ofLp (e.symm (xp, xa)) := fun xp ↦ by
      rw [physLiftFun_apply, hcoord xp]
      have hslice : (WithLp.toLp 2 (fun yp ↦ φ.ofLp (splicePhysAnc (e.symm (xp, xa)) yp)) :
          physSpace Lx Ly) = φa := by
        apply PiLp.ext; intro yp
        change φ.ofLp (splicePhysAnc (e.symm (xp, xa)) yp) = φ.ofLp (e.symm (yp, xa))
        rw [hmatch xp yp]
      rw [hslice]
    change ∑ xp, φ.ofLp (e.symm (xp, xa)) *
          starRingEnd ℂ ((physLiftFun T.adjoint ψ).ofLp (e.symm (xp, xa))) =
        ∑ xp, (physLiftFun T φ).ofLp (e.symm (xp, xa)) *
          starRingEnd ℂ (ψ.ofLp (e.symm (xp, xa)))
    simp_rw [← hlhs, ← hrhs]
    exact hinner'

lemma physLift_physX {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    physLift Lx Ly (physX q) = extX q := by
  ext ψ x
  change (physLiftFun (physX q) ψ).ofLp x = (extX q ψ).ofLp x
  rw [physLiftFun_apply, physX_def, pauliXOp_apply, extX_def, pauliXOp_apply]
  change ψ.ofLp (splicePhysAnc x
      (bitFlip (bareIdx q) fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)))) =
    ψ.ofLp (bitFlip (physIdx q) x)
  have hcfg : splicePhysAnc x
      (bitFlip (bareIdx q) fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) =
      bitFlip (physIdx q) x := by
    ext k
    rcases h : (extEquivFin Lx Ly).symm k with p | s
    · have hp : physIdx p = k := by
        have hk := (extEquivFin Lx Ly).apply_symm_apply k
        simpa [physIdx, h] using hk
      rw [← hp, splicePhysAnc_physIdx]
      by_cases hpq : p = q
      · subst hpq; simp [bareIdx]
      · have hne : bareIdx p ≠ bareIdx q := by simpa using hpq
        have hne' : physIdx p ≠ physIdx q := by simpa using hpq
        rw [bitFlip_ne _ hne', bitFlip_ne _ hne]
        simp [bareIdx]
    · have hs : ancIdx s = k := by
        have hk := (extEquivFin Lx Ly).apply_symm_apply k
        simpa [ancIdx, h] using hk
      rw [← hs, splicePhysAnc_ancIdx, bitFlip_ne _ (ancIdx_ne_physIdx s q)]
  rw [hcfg]

lemma physLift_physZ {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    physLift Lx Ly (physZ q) = extZ q := by
  ext ψ x
  change (physLiftFun (physZ q) ψ).ofLp x = (extZ q ψ).ofLp x
  rw [physLiftFun_apply, physZ_def, pauliZOp_apply, extZ_def, pauliZOp_apply]
  have h1 : x (physIdx ((bareIdxEquiv Lx Ly).symm (bareIdx q))) = x (physIdx q) := by
    simp [bareIdx]
  have h2 : (WithLp.toLp 2 (fun yp ↦ ψ.ofLp (splicePhysAnc x yp)) : physSpace Lx Ly).ofLp
      (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) = ψ.ofLp x := by
    change ψ.ofLp (splicePhysAnc x (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)))) = ψ.ofLp x
    rw [splicePhysAnc_self]
  rw [h1, h2]

lemma physLift_barePlaquette {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    physLift Lx Ly (barePlaquette q) = extBarePlaquette q := by
  rw [barePlaquette_def, pauliZProd_eq_noncommProd, extBarePlaquette_def,
    pauliZProd_eq_noncommProd, extBarePlaqSupport]
  have h1 : ((plaquetteCorners q).image bareIdx).noncommProd pauliZOp
      (fun i _ j _ _ ↦ pauliZOp_commute i j) =
      (plaquetteCorners q).noncommProd (fun p ↦ pauliZOp (bareIdx p))
        (fun _ _ _ _ _ ↦ pauliZOp_commute _ _) :=
    noncommProd_image (plaquetteCorners q) bareIdx (bareIdx_injective Lx Ly) pauliZOp _
  have h2 : ((plaquetteCorners q).image physIdx).noncommProd pauliZOp
      (fun i _ j _ _ ↦ pauliZOp_commute i j) =
      (plaquetteCorners q).noncommProd (fun p ↦ pauliZOp (physIdx p))
        (fun _ _ _ _ _ ↦ pauliZOp_commute _ _) :=
    noncommProd_image (plaquetteCorners q) physIdx (physIdx_injective Lx Ly) pauliZOp _
  have hmap := Finset.map_noncommProd (plaquetteCorners q) (fun p ↦ pauliZOp (bareIdx p))
    (fun _ _ _ _ _ ↦ pauliZOp_commute _ _) (physLift Lx Ly)
  rw [h1, h2]
  change (physLift Lx Ly) ((plaquetteCorners q).noncommProd (fun p ↦ pauliZOp (bareIdx p))
    (fun _ _ _ _ _ ↦ pauliZOp_commute _ _)) = _
  rw [hmap]
  refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
  change physLift Lx Ly (pauliZOp (bareIdx p)) = pauliZOp (physIdx p)
  rw [← physZ_def, physLift_physZ, extZ_def]

lemma physLift_etaRow {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (j : ZMod Ly) :
    physLift Lx Ly (etaRow j) = extEtaRow j := by
  rw [etaRow_def, pauliXProd_eq_noncommProd, extEtaRow_def, pauliXProd_eq_noncommProd]
  have h1 : ((Finset.univ : Finset (ZMod Lx)).image (fun i ↦ bareIdx (i, j))).noncommProd
      pauliXOp (fun a _ b _ _ ↦ pauliXOp_commute a b) =
      (Finset.univ : Finset (ZMod Lx)).noncommProd (fun i ↦ pauliXOp (bareIdx (i, j)))
        (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) :=
    noncommProd_image Finset.univ (fun i : ZMod Lx ↦ bareIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (bareIdx_injective Lx Ly h)).1) pauliXOp _
  have h2 : ((Finset.univ : Finset (ZMod Lx)).image (fun i ↦ physIdx (i, j))).noncommProd
      pauliXOp (fun a _ b _ _ ↦ pauliXOp_commute a b) =
      (Finset.univ : Finset (ZMod Lx)).noncommProd (fun i ↦ pauliXOp (physIdx (i, j)))
        (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) :=
    noncommProd_image Finset.univ (fun i : ZMod Lx ↦ physIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (physIdx_injective Lx Ly h)).1) pauliXOp _
  have hmap := Finset.map_noncommProd (Finset.univ : Finset (ZMod Lx))
    (fun i ↦ pauliXOp (bareIdx (i, j))) (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) (physLift Lx Ly)
  rw [h1, h2]
  change (physLift Lx Ly) ((Finset.univ : Finset (ZMod Lx)).noncommProd
    (fun i ↦ pauliXOp (bareIdx (i, j))) (fun _ _ _ _ _ ↦ pauliXOp_commute _ _)) = _
  rw [hmap]
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  change physLift Lx Ly (pauliXOp (bareIdx (i, j))) = pauliXOp (physIdx (i, j))
  rw [← physX_def, physLift_physX, extX_def]

lemma physLift_etaCol {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (i : ZMod Lx) :
    physLift Lx Ly (etaCol i) = extEtaCol i := by
  rw [etaCol_def, pauliXProd_eq_noncommProd, extEtaCol_def, pauliXProd_eq_noncommProd]
  have h1 : ((Finset.univ : Finset (ZMod Ly)).image (fun j ↦ bareIdx (i, j))).noncommProd
      pauliXOp (fun a _ b _ _ ↦ pauliXOp_commute a b) =
      (Finset.univ : Finset (ZMod Ly)).noncommProd (fun j ↦ pauliXOp (bareIdx (i, j)))
        (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) :=
    noncommProd_image Finset.univ (fun j : ZMod Ly ↦ bareIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (bareIdx_injective Lx Ly h)).2) pauliXOp _
  have h2 : ((Finset.univ : Finset (ZMod Ly)).image (fun j ↦ physIdx (i, j))).noncommProd
      pauliXOp (fun a _ b _ _ ↦ pauliXOp_commute a b) =
      (Finset.univ : Finset (ZMod Ly)).noncommProd (fun j ↦ pauliXOp (physIdx (i, j)))
        (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) :=
    noncommProd_image Finset.univ (fun j : ZMod Ly ↦ physIdx (i, j))
      (fun a b h ↦ (Prod.ext_iff.mp (physIdx_injective Lx Ly h)).2) pauliXOp _
  have hmap := Finset.map_noncommProd (Finset.univ : Finset (ZMod Ly))
    (fun j ↦ pauliXOp (bareIdx (i, j))) (fun _ _ _ _ _ ↦ pauliXOp_commute _ _) (physLift Lx Ly)
  rw [h1, h2]
  change (physLift Lx Ly) ((Finset.univ : Finset (ZMod Ly)).noncommProd
    (fun j ↦ pauliXOp (bareIdx (i, j))) (fun _ _ _ _ _ ↦ pauliXOp_commute _ _)) = _
  rw [hmap]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  change physLift Lx Ly (pauliXOp (bareIdx (i, j))) = pauliXOp (physIdx (i, j))
  rw [← physX_def, physLift_physX, extX_def]

lemma physLift_transOneOne {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    physLift Lx Ly (transOneOne Lx Ly) = extTransOneOne Lx Ly := by
  ext ψ x
  change (physLiftFun (transOneOne Lx Ly) ψ).ofLp x = (extTransOneOne Lx Ly ψ).ofLp x
  rw [physLiftFun_apply, transOneOne_apply, extTransOneOne_apply]
  change ψ.ofLp (splicePhysAnc x
      ((fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) ∘ transOneOneEquiv Lx Ly)) =
    ψ.ofLp (x ∘ extTransOneOneEquiv Lx Ly)
  have hcfg : splicePhysAnc x
      ((fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) ∘ transOneOneEquiv Lx Ly) =
      x ∘ extTransOneOneEquiv Lx Ly := by
    ext k
    have hk := (extEquivFin Lx Ly).apply_symm_apply k
    rcases h : (extEquivFin Lx Ly).symm k with q | s
    · have hq : physIdx q = k := by simpa [physIdx, h] using hk
      rw [← hq, splicePhysAnc_physIdx]
      simp [transOneOneEquiv, extTransOneOneEquiv, bareIdx, physIdx]
    · have hs : ancIdx s = k := by simpa [ancIdx, h] using hk
      rw [← hs, splicePhysAnc_ancIdx]
      simp [extTransOneOneEquiv, ancIdx]
  rw [hcfg]

/-- Isometric physical-sector embedding `|α⟩ ↦ |α⟩ ⊗ |0⟩_anc` into `extSpace Lx Ly`. -/
noncomputable def ancKet0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    physSpace Lx Ly →ₗᵢ[ℂ] extSpace Lx Ly where
  toLinearMap :=
    { toFun := fun α ↦ WithLp.toLp 2 (fun x ↦
        if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
          α.ofLp (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)))
        else 0)
      map_add' := fun α β ↦ by
        apply PiLp.ext; intro x
        change (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
            (α + β).ofLp _ else 0) =
          (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then α.ofLp _ else 0) +
          (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then β.ofLp _ else 0)
        split_ifs with h <;> simp
      map_smul' := fun c α ↦ by
        apply PiLp.ext; intro x
        change (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
            (c • α).ofLp _ else 0) =
          c * (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then α.ofLp _ else 0)
        split_ifs with h <;> simp }
  norm_map' := fun α ↦ by
    classical
    let e := extBitEquiv Lx Ly
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    have hsum : (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
        ‖if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
            α.ofLp (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0‖ ^ 2) =
        ∑ p : (Fin (Lx * Ly) → Bool) × (BoundarySite Lx Ly → Bool),
          ‖if ∀ s : BoundarySite Lx Ly, (e.symm p) (ancIdx s) = false then
            α.ofLp (fun i ↦ (e.symm p) (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0‖ ^ 2 :=
      (e.symm.sum_comp _).symm
    change (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
        ‖if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
            α.ofLp (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0‖ ^ 2) =
      ∑ i, ‖α.ofLp i‖ ^ 2
    rw [hsum, Fintype.sum_prod_type_right]
    have hzero : ∀ xa : BoundarySite Lx Ly → Bool, xa ≠ (fun _ ↦ false) →
        ∑ xp : Fin (Lx * Ly) → Bool,
          ‖(if ∀ s, (e.symm (xp, xa)) (ancIdx s) = false then
              α.ofLp (fun i ↦ (e.symm (xp, xa)) (physIdx ((bareIdxEquiv Lx Ly).symm i)))
            else 0)‖ ^ 2 = 0 := by
      intro xa hxa
      refine Finset.sum_eq_zero fun xp _ ↦ ?_
      have hne : ¬ ∀ s : BoundarySite Lx Ly, (e.symm (xp, xa)) (ancIdx s) = false := by
        intro hall
        apply hxa
        ext s
        simpa [e, extBitEquiv, ancIdx] using hall s
      split_ifs
      simp
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun xa _ hxa ↦ hzero xa hxa) (by simp)]
    refine Finset.sum_congr rfl fun xp _ ↦ ?_
    have hall : ∀ s : BoundarySite Lx Ly, (e.symm (xp, fun _ ↦ false)) (ancIdx s) = false :=
      fun s ↦ by simp [e, extBitEquiv, ancIdx]
    have hcoord : (fun i ↦ (e.symm (xp, fun _ ↦ false)) (physIdx ((bareIdxEquiv Lx Ly).symm i))) =
        xp := by
      ext i
      change (match (extEquivFin Lx Ly).symm (physIdx ((bareIdxEquiv Lx Ly).symm i)) with
        | Sum.inl q => xp (bareIdx q)
        | Sum.inr _ => false) = xp i
      simp [physIdx, bareIdx]
    split_ifs
    rw [hcoord]

lemma ancKet0_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (α : physSpace Lx Ly)
    (x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool) :
    (ancKet0 Lx Ly α).ofLp x =
      if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
        α.ofLp (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i)))
      else 0 := by
  rfl

/-- Projection from `extSpace Lx Ly` onto the $|0\rangle_{\mathrm{anc}}$ physical sector. -/
noncomputable def ancBra0 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    extSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly where
  toFun ψ := WithLp.toLp 2 (fun xp ↦ ψ.ofLp (fun k ↦ match (extEquivFin Lx Ly).symm k with
    | Sum.inl q => xp (bareIdx q)
    | Sum.inr _ => false))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ancBra0_apply {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (ψ : extSpace Lx Ly) (xp : Fin (Lx * Ly) → Bool) :
    (ancBra0 Lx Ly ψ).ofLp xp = ψ.ofLp (fun k ↦ match (extEquivFin Lx Ly).symm k with
      | Sum.inl q => xp (bareIdx q)
      | Sum.inr _ => false) := by
  rfl

lemma ancKet0_adjoint_eq_ancBra0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    (ancKet0 Lx Ly).toLinearMap.adjoint = ancBra0 Lx Ly := by
  classical
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro ψ α
  let e := extBitEquiv Lx Ly
  simp only [PiLp.inner_apply, RCLike.inner_apply, ancBra0_apply,
    LinearIsometry.coe_toLinearMap, ancKet0_apply]
  have hsum :
      (∑ x : Fin (Lx * Ly + (Lx + Ly - 1)) → Bool,
        (if ∀ s : BoundarySite Lx Ly, x (ancIdx s) = false then
            α.ofLp (fun i ↦ x (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0) *
          starRingEnd ℂ (ψ.ofLp x)) =
      ∑ p : (Fin (Lx * Ly) → Bool) × (BoundarySite Lx Ly → Bool),
        (if ∀ s : BoundarySite Lx Ly, (e.symm p) (ancIdx s) = false then
            α.ofLp (fun i ↦ (e.symm p) (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0) *
          starRingEnd ℂ (ψ.ofLp (e.symm p)) :=
    (e.symm.sum_comp _).symm
  change (∑ xp : Fin (Lx * Ly) → Bool,
      α.ofLp xp * starRingEnd ℂ (ψ.ofLp (fun k ↦ match (extEquivFin Lx Ly).symm k with
        | Sum.inl q => xp (bareIdx q)
        | Sum.inr _ => false))) = _
  rw [hsum, Fintype.sum_prod_type_right]
  have hzero : ∀ xa : BoundarySite Lx Ly → Bool, xa ≠ (fun _ ↦ false) →
      ∑ xp : Fin (Lx * Ly) → Bool,
        (if ∀ s, (e.symm (xp, xa)) (ancIdx s) = false then
            α.ofLp (fun i ↦ (e.symm (xp, xa)) (physIdx ((bareIdxEquiv Lx Ly).symm i)))
          else 0) *
          starRingEnd ℂ (ψ.ofLp (e.symm (xp, xa))) = 0 := by
    intro xa hxa
    refine Finset.sum_eq_zero fun xp _ ↦ ?_
    have hne : ¬ ∀ s : BoundarySite Lx Ly, (e.symm (xp, xa)) (ancIdx s) = false := by
      intro hall; apply hxa; ext s
      simpa [e, extBitEquiv, ancIdx] using hall s
    split_ifs
    simp
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun xa _ hxa ↦ hzero xa hxa) (by simp)]
  refine Finset.sum_congr rfl fun xp _ ↦ ?_
  have hall : ∀ s : BoundarySite Lx Ly, (e.symm (xp, fun _ ↦ false)) (ancIdx s) = false :=
    fun s ↦ by simp [e, extBitEquiv, ancIdx]
  have hcoord : (fun i ↦ (e.symm (xp, fun _ ↦ false)) (physIdx ((bareIdxEquiv Lx Ly).symm i))) =
      xp := by
    ext i
    change (match (extEquivFin Lx Ly).symm (physIdx ((bareIdxEquiv Lx Ly).symm i)) with
      | Sum.inl q => xp (bareIdx q)
      | Sum.inr _ => false) = xp i
    simp [physIdx, bareIdx]
  have hmatch : e.symm (xp, fun _ ↦ false) = (fun k ↦ match (extEquivFin Lx Ly).symm k with
      | Sum.inl q => xp (bareIdx q)
      | Sum.inr _ => false) := by
    ext k
    rcases h : (extEquivFin Lx Ly).symm k with q | s
    · simp [e, extBitEquiv, h]
    · simp [e, extBitEquiv, h]
  split_ifs
  rw [hcoord, hmatch]

lemma ancKet0_comp_adjoint_eq_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    (ancKet0 Lx Ly).toLinearMap ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint = projPlus Lx Ly := by
  rw [ancKet0_adjoint_eq_ancBra0]
  ext ψ x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    ancKet0_apply, ancBra0_apply, projPlus_apply]
  split_ifs with h
  · change ψ.ofLp (fun k ↦ match (extEquivFin Lx Ly).symm k with
        | Sum.inl q => x (physIdx ((bareIdxEquiv Lx Ly).symm (bareIdx q)))
        | Sum.inr _ => false) = ψ.ofLp x
    have hcfg : (fun k ↦ match (extEquivFin Lx Ly).symm k with
        | Sum.inl q => x (physIdx ((bareIdxEquiv Lx Ly).symm (bareIdx q)))
        | Sum.inr _ => false) = x := by
      ext k
      have hk := (extEquivFin Lx Ly).apply_symm_apply k
      rcases hk0 : (extEquivFin Lx Ly).symm k with q | s
      · have hq : physIdx q = k := by simpa [physIdx, hk0] using hk
        simp [bareIdx, hq]
      · have hs : ancIdx s = k := by simpa [ancIdx, hk0] using hk
        rw [← hs, h s]
    exact congrArg ψ.ofLp hcfg
  · rfl

lemma projPlus_comp_ancKet0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] :
    projPlus Lx Ly ∘ₗ (ancKet0 Lx Ly).toLinearMap = (ancKet0 Lx Ly).toLinearMap := by
  ext α x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    projPlus_apply, ancKet0_apply]
  split_ifs <;> rfl

lemma physLift_comp_ancKet0 {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :
    physLift Lx Ly T ∘ₗ (ancKet0 Lx Ly).toLinearMap = (ancKet0 Lx Ly).toLinearMap ∘ₗ T := by
  ext α x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
    ancKet0_apply]
  change (physLiftFun T (ancKet0 Lx Ly α)).ofLp x = _
  rw [physLiftFun_apply]
  split_ifs with h
  · have hslice : (WithLp.toLp 2 (fun yp ↦ (ancKet0 Lx Ly α).ofLp (splicePhysAnc x yp)) :
        physSpace Lx Ly) = α := by
      apply PiLp.ext; intro yp
      rw [ancKet0_apply]
      have hsp : ∀ s : BoundarySite Lx Ly, splicePhysAnc x yp (ancIdx s) = false := fun s ↦ by
        rw [splicePhysAnc_ancIdx, h s]
      simp [hsp, splicePhysAnc_physIdx, bareIdx]
    rw [hslice]
  · have hzero : (WithLp.toLp 2 (fun yp ↦ (ancKet0 Lx Ly α).ofLp (splicePhysAnc x yp)) :
        physSpace Lx Ly) = 0 := by
      apply PiLp.ext; intro yp
      rw [ancKet0_apply]
      have hne : ¬ ∀ s : BoundarySite Lx Ly, splicePhysAnc x yp (ancIdx s) = false := fun hall ↦
        h fun s ↦ by simpa [splicePhysAnc_ancIdx] using hall s
      change (if ∀ s : BoundarySite Lx Ly, splicePhysAnc x yp (ancIdx s) = false then
        α.ofLp (fun i ↦ splicePhysAnc x yp (physIdx ((bareIdxEquiv Lx Ly).symm i))) else 0) = 0
      split_ifs
      rfl
    rw [hzero, map_zero]
    rfl

lemma projPlus_comm_physLift {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) :
    projPlus Lx Ly * physLift Lx Ly T = physLift Lx Ly T * projPlus Lx Ly := by
  rw [← ancKet0_comp_adjoint_eq_projPlus]
  change (ancKet0 Lx Ly).toLinearMap ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint ∘ₗ physLift Lx Ly T =
    physLift Lx Ly T ∘ₗ (ancKet0 Lx Ly).toLinearMap ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint
  have h1 : (ancKet0 Lx Ly).toLinearMap.adjoint ∘ₗ physLift Lx Ly T =
      T ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint := by
    apply LinearMap.adjoint.injective
    simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    rw [← LinearMap.star_eq_adjoint, ← map_star, LinearMap.star_eq_adjoint]
    exact physLift_comp_ancKet0 T.adjoint
  have h2 : (ancKet0 Lx Ly).toLinearMap ∘ₗ (T ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint) =
      physLift Lx Ly T ∘ₗ ((ancKet0 Lx Ly).toLinearMap ∘ₗ (ancKet0 Lx Ly).toLinearMap.adjoint) := by
    rw [← LinearMap.comp_assoc, ← physLift_comp_ancKet0 T, LinearMap.comp_assoc]
  rw [h1]
  exact h2

lemma extXuMooreHam_mul_projPlus {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (g : ℝ) :
    extXuMooreHam g * projPlus Lx Ly = -(physLift Lx Ly (xuMooreHam g)) * projPlus Lx Ly := by
  rw [extXuMooreHam_def, xuMooreHam_def, map_neg, neg_neg, Finset.sum_mul, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_add, map_smul, map_smul, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, smul_mul_assoc, physLift_barePlaquette, physLift_physX,
    extPlaquette_mul_projPlus]

end ProjectionsAndLifting

end Papers.arxiv_2512_21436
