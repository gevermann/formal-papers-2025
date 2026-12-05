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

public import Papers.arxiv_2512_21436.FullGaugingTorus

/-!
# Rectangular Partial Gauging and Closed/Open Boundary Defect Decompositions

Formalizes Supplemental Material Sec. III.B (`partGaugedSpace`, `partGaugedHam`, `partGaussOp`,
`projPartGauss`, `finrank_range_projPartGauss` = $2^{L_x L_y + S_x + S_y - 1}$, dressed
operators `pgTildeX`/`pgTildeZ`, `partGaugedHam_mul_projPartGauss`, and the corner/edge defect
decomposition `partGaugedProjHam_plaqSum_decomp`).
-/

public section

namespace Papers.arxiv_2512_21436

open QuantumInformation
open scoped InnerProductSpace

section PartialGaugingRectangle

/-- Rectangular plaquette set $P^\sigma_q$ ($Q_x \le i < Q_x + S_x$, $Q_y \le j < Q_y + S_y$). -/
def pgPlaqSites (Qx Qy Sx Sy : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico Qx (Qx + Sx) ×ˢ Finset.Ico Qy (Qy + Sy)
/-- Subregion vertex set $R$ ($Q_x \le i \le Q_x + S_x$, $Q_y \le j \le Q_y + S_y$). -/
def pgRegionVerts (Qx Qy Sx Sy : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc Qx (Qx + Sx) ×ˢ Finset.Icc Qy (Qy + Sy)
/-- Strict interior vertices $R \setminus \partial R$. -/
def pgInteriorVerts (Qx Qy Sx Sy : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ioo Qx (Qx + Sx) ×ˢ Finset.Ioo Qy (Qy + Sy)
/-- Boundary vertices $\partial R = R \setminus (R \setminus \partial R)$. -/
def pgBoundaryVerts (Qx Qy Sx Sy : ℕ) : Finset (ℕ × ℕ) :=
  pgRegionVerts Qx Qy Sx Sy \ pgInteriorVerts Qx Qy Sx Sy
/-- Canonical torus embedding $\mathbb{N} \times \mathbb{N} \to \mathrm{TorusSite}\; L_x\; L_y$. -/
def torusSiteOfNat (Lx Ly : ℕ) (p : ℕ × ℕ) : TorusSite Lx Ly := ((p.1 : ZMod Lx), (p.2 : ZMod Ly))
/-- Four corners $\{p, p+\hat x, p+\hat y, p+\hat x+\hat y\}$ of plaquette $p$. -/
def natPlaqCorners (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}
/-- Four ancilla plaquettes around vertex $v \in R \setminus \partial R$. -/
def natGaussAncCorners (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {v, (v.1 - 1, v.2), (v.1, v.2 - 1), (v.1 - 1, v.2 - 1)}
lemma pgPlaqSites_def (Qx Qy Sx Sy : ℕ) :
    pgPlaqSites Qx Qy Sx Sy = Finset.Ico Qx (Qx + Sx) ×ˢ Finset.Ico Qy (Qy + Sy) := by rfl
lemma pgRegionVerts_def (Qx Qy Sx Sy : ℕ) :
    pgRegionVerts Qx Qy Sx Sy = Finset.Icc Qx (Qx + Sx) ×ˢ Finset.Icc Qy (Qy + Sy) := by rfl
lemma pgInteriorVerts_def (Qx Qy Sx Sy : ℕ) :
    pgInteriorVerts Qx Qy Sx Sy = Finset.Ioo Qx (Qx + Sx) ×ˢ Finset.Ioo Qy (Qy + Sy) := by rfl
lemma pgBoundaryVerts_def (Qx Qy Sx Sy : ℕ) :
    pgBoundaryVerts Qx Qy Sx Sy = pgRegionVerts Qx Qy Sx Sy \ pgInteriorVerts Qx Qy Sx Sy := by rfl
lemma torusSiteOfNat_def (Lx Ly : ℕ) (p : ℕ × ℕ) :
    torusSiteOfNat Lx Ly p = ((p.1 : ZMod Lx), (p.2 : ZMod Ly)) := by rfl
lemma natPlaqCorners_def (p : ℕ × ℕ) :
    natPlaqCorners p = {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} := by rfl
lemma natGaussAncCorners_def (v : ℕ × ℕ) :
    natGaussAncCorners v = {v, (v.1 - 1, v.2), (v.1, v.2 - 1), (v.1 - 1, v.2 - 1)} := by rfl
private lemma torusSiteOfNat_injOn_region {Lx Ly Qx Qy Sx Sy : ℕ}
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    Set.InjOn (torusSiteOfNat Lx Ly) (pgRegionVerts Qx Qy Sx Sy) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  simp only [Finset.mem_coe, pgRegionVerts_def, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
  simp only [torusSiteOfNat_def, Prod.mk.injEq] at heq
  have h1 := congr_arg ZMod.val heq.1; have h2 := congr_arg ZMod.val heq.2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
  exact Prod.ext h1 h2
lemma image_natPlaqCorners_torusSiteOfNat (Lx Ly : ℕ) (p : ℕ × ℕ) :
    (natPlaqCorners p).image (torusSiteOfNat Lx Ly) =
      plaquetteCorners (torusSiteOfNat Lx Ly p) := by
  simp only [natPlaqCorners_def, plaquetteCorners_def, torusSiteOfNat_def, Finset.image_insert,
    Finset.image_singleton, Nat.cast_add, Nat.cast_one, Prod.mk_add_mk, add_zero]
private lemma mem_natPlaqCorners_iff_mem_natGaussAncCorners {p v : ℕ × ℕ}
    (hv1 : 1 ≤ v.1) (hv2 : 1 ≤ v.2) : v ∈ natPlaqCorners p ↔ p ∈ natGaussAncCorners v := by
  simp only [natPlaqCorners_def, natGaussAncCorners_def, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff]; omega
private lemma natPlaqCorners_subset_pgRegionVerts {Qx Qy Sx Sy : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ pgPlaqSites Qx Qy Sx Sy) : natPlaqCorners p ⊆ pgRegionVerts Qx Qy Sx Sy := by
  simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at hp
  intro _ hv; simp only [natPlaqCorners_def, Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [pgRegionVerts_def, Finset.mem_product, Finset.mem_Icc]
  rcases hv with rfl | rfl | rfl | rfl <;> omega
private lemma natGaussAncCorners_subset_pgPlaqSites {Qx Qy Sx Sy : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) : natGaussAncCorners v ⊆ pgPlaqSites Qx Qy Sx Sy := by
  simp only [pgInteriorVerts_def, Finset.mem_product, Finset.mem_Ioo] at hv
  intro _ hp; simp only [natGaussAncCorners_def, Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico]
  rcases hp with rfl | rfl | rfl | rfl <;> omega
/-- Partial-gauged Hilbert space $\mathcal{H} \otimes \mathcal{H}_{\mathrm{ancilla}}$
with $L_x L_y$ matter qubits and $S_x S_y$ ancilla qubits (SM III.B, L3354). -/
abbrev partGaugedSpace (Lx Ly Sx Sy : ℕ) := QubitSpace (Lx * Ly + Sx * Sy)
/-- Canonical equivalence `(TorusSite Lx Ly ⊕ (Fin Sx × Fin Sy)) ≃ Fin (Lx * Ly + Sx * Sy)`. -/
def partGaugedEquivFin (Lx Ly Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] :
    (TorusSite Lx Ly ⊕ (Fin Sx × Fin Sy)) ≃ Fin (Lx * Ly + Sx * Sy) :=
  (Equiv.sumCongr (bareIdxEquiv Lx Ly) finProdFinEquiv).trans finSumFinEquiv
/-- Physical qubit index in `partGaugedSpace Lx Ly Sx Sy`. -/
def pgPhysIdx {Lx Ly Sx Sy : ℕ} [NeZero Lx] [NeZero Ly] (q : TorusSite Lx Ly) :
    Fin (Lx * Ly + Sx * Sy) := partGaugedEquivFin Lx Ly Sx Sy (Sum.inl q)
/-- Ancilla qubit index for rectangle plaquette `p` in `partGaugedSpace Lx Ly Sx Sy`. -/
def pgAncIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (Qx Qy : ℕ) {Sx Sy : ℕ}
    [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) : Fin (Lx * Ly + Sx * Sy) :=
  partGaugedEquivFin Lx Ly Sx Sy (Sum.inr (⟨(p.1 - Qx) % Sx, Nat.mod_lt _ (NeZero.pos Sx)⟩,
    ⟨(p.2 - Qy) % Sy, Nat.mod_lt _ (NeZero.pos Sy)⟩))
lemma pgPhysIdx_injective (Lx Ly Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] :
    Function.Injective (pgPhysIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)) :=
  (partGaugedEquivFin Lx Ly Sx Sy).injective.comp Sum.inl_injective
@[simp] lemma pgPhysIdx_inj {Lx Ly Sx Sy : ℕ} [NeZero Lx] [NeZero Ly] {q₁ q₂ : TorusSite Lx Ly} :
    pgPhysIdx (Sx := Sx) (Sy := Sy) q₁ = pgPhysIdx (Sx := Sx) (Sy := Sy) q₂ ↔ q₁ = q₂ :=
  (pgPhysIdx_injective Lx Ly Sx Sy).eq_iff
@[simp] lemma pgPhysIdx_ne_pgAncIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (Qx Qy : ℕ) {Sx Sy : ℕ} [NeZero Sx] [NeZero Sy] (q : TorusSite Lx Ly) (p : ℕ × ℕ) :
    pgPhysIdx (Sx := Sx) (Sy := Sy) q ≠ pgAncIdx Qx Qy p := fun h ↦ by
  cases (partGaugedEquivFin Lx Ly Sx Sy).injective h
@[simp] lemma pgAncIdx_ne_pgPhysIdx {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (Qx Qy : ℕ) {Sx Sy : ℕ} [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) (q : TorusSite Lx Ly) :
    pgAncIdx Qx Qy p ≠ pgPhysIdx (Sx := Sx) (Sy := Sy) q := (pgPhysIdx_ne_pgAncIdx Qx Qy q p).symm
lemma pgAncIdx_injOn {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (Qx Qy Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] : Set.InjOn
      (pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy)) (pgPlaqSites Qx Qy Sx Sy) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  simp only [Finset.mem_coe, pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at h₁ h₂
  have hin := Sum.inr.inj ((partGaugedEquivFin Lx Ly Sx Sy).injective heq)
  simp only [Prod.ext_iff, Fin.ext_iff] at hin
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hin
  exact Prod.ext (by omega) (by omega)
/-- Torus plaquette image of `pgPlaqSites`. -/
def pgPlaqTorusSites (Lx Ly Qx Qy Sx Sy : ℕ) : Finset (TorusSite Lx Ly) :=
  (pgPlaqSites Qx Qy Sx Sy).image (torusSiteOfNat Lx Ly)
/-- Torus vertex image of `pgInteriorVerts`. -/
def pgIntTorusVerts (Lx Ly Qx Qy Sx Sy : ℕ) : Finset (TorusSite Lx Ly) :=
  (pgInteriorVerts Qx Qy Sx Sy).image (torusSiteOfNat Lx Ly)
lemma pgPlaqTorusSites_def (Lx Ly Qx Qy Sx Sy : ℕ) :
    pgPlaqTorusSites Lx Ly Qx Qy Sx Sy =
      (pgPlaqSites Qx Qy Sx Sy).image (torusSiteOfNat Lx Ly) := by
  rfl
lemma pgIntTorusVerts_def (Lx Ly Qx Qy Sx Sy : ℕ) :
    pgIntTorusVerts Lx Ly Qx Qy Sx Sy =
      (pgInteriorVerts Qx Qy Sx Sy).image (torusSiteOfNat Lx Ly) := by rfl
section PGOperators

section PGImplicit1
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {Sx Sy : ℕ}
/-- Physical qubit index on `partGaugedSpace Lx Ly Sx Sy` from coordinates `w : ℕ × ℕ`. -/
abbrev pgPhysW (w : ℕ × ℕ) :
    Fin (Lx * Ly + Sx * Sy) := pgPhysIdx (torusSiteOfNat Lx Ly w)
/-- Physical Pauli-$X_q$ on `partGaugedSpace Lx Ly Sx Sy`. -/
def pgX (q : TorusSite Lx Ly) : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliXOp (pgPhysIdx q)
/-- Physical Pauli-$Z_q$ on `partGaugedSpace Lx Ly Sx Sy`. -/
def pgZ (q : TorusSite Lx Ly) : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliZOp (pgPhysIdx q)
/-- Bare plaquette $B_q$ on `partGaugedSpace Lx Ly Sx Sy`. -/
def pgBarePlaquette (q : TorusSite Lx Ly) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliZProd ((plaquetteCorners q).image pgPhysIdx)
lemma pgX_def (q : TorusSite Lx Ly) : pgX (Sx := Sx) (Sy := Sy) q = pauliXOp (pgPhysIdx q) := by rfl
lemma pgZ_def (q : TorusSite Lx Ly) : pgZ (Sx := Sx) (Sy := Sy) q = pauliZOp (pgPhysIdx q) := by rfl
lemma pgBarePlaquette_def (q : TorusSite Lx Ly) :
    pgBarePlaquette (Sx := Sx) (Sy := Sy) q =
      pauliZProd ((plaquetteCorners q).image pgPhysIdx) := by
  rfl
end PGImplicit1

/-- Boundary $Z$-leg product $\prod_{w \in \mathrm{corners}(p) \cap \partial R} Z_w$. -/
def pgBoundaryZProd (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] (p : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliZProd ((natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy).image
    (fun v ↦ pgPhysIdx (torusSiteOfNat Lx Ly v)))
lemma pgBoundaryZProd_def (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] (p : ℕ × ℕ) :
    pgBoundaryZProd Lx Ly Qx Qy Sx Sy p = pauliZProd ((natPlaqCorners p ∩
      pgBoundaryVerts Qx Qy Sx Sy).image (fun v ↦ pgPhysIdx (torusSiteOfNat Lx Ly v))) := by rfl

section PGImplicit2
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {Sx Sy : ℕ}
/-- Ancilla Pauli-$\sigma^x_p$ on `partGaugedSpace Lx Ly Sx Sy`. -/
def pgAncX (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy := pauliXOp (pgAncIdx Qx Qy p)
/-- Ancilla Pauli-$\sigma^z_p$ on `partGaugedSpace Lx Ly Sx Sy`. -/
def pgAncZ (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy := pauliZOp (pgAncIdx Qx Qy p)
lemma pgAncX_def (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) : pgAncX (Lx := Lx) (Ly := Ly)
    (Sx := Sx) (Sy := Sy) Qx Qy p = pauliXOp (pgAncIdx Qx Qy p) := by rfl
lemma pgAncZ_def (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) : pgAncZ (Lx := Lx) (Ly := Ly)
    (Sx := Sx) (Sy := Sy) Qx Qy p = pauliZOp (pgAncIdx Qx Qy p) := by rfl
/-- Interior Gauss-law operator $G_v$ for $v \in R \setminus \partial R$ (SM III.B, L3359). -/
def partGaussOp (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (v : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pgX (torusSiteOfNat Lx Ly v) * pgAncZ Qx Qy v * pgAncZ Qx Qy (v.1 - 1, v.2) *
    pgAncZ Qx Qy (v.1, v.2 - 1) * pgAncZ Qx Qy (v.1 - 1, v.2 - 1)
lemma partGaussOp_def (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (v : ℕ × ℕ) :
    partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v =
      pgX (torusSiteOfNat Lx Ly v) * pgAncZ Qx Qy v * pgAncZ Qx Qy (v.1 - 1, v.2) *
        pgAncZ Qx Qy (v.1, v.2 - 1) * pgAncZ Qx Qy (v.1 - 1, v.2 - 1) := by rfl
private lemma partGaussOp_eq_mul_pauliZProd {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy] {v : ℕ × ℕ}
    (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) : partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx)
      (Sy := Sy) Qx Qy v = pgX (torusSiteOfNat Lx Ly v) *
        pauliZProd ((natGaussAncCorners v).image (pgAncIdx Qx Qy)) := by
  have hsub := natGaussAncCorners_subset_pgPlaqSites hv
  simp only [pgInteriorVerts_def, Finset.mem_product, Finset.mem_Ioo] at hv
  have hd : ∀ p q : ℕ × ℕ, p ∈ natGaussAncCorners v → q ∈ natGaussAncCorners v → p ≠ q →
      pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p ≠ pgAncIdx Qx Qy q :=
    fun p q hp hq hne he ↦ hne (pgAncIdx_injOn Qx Qy Sx Sy (hsub hp) (hsub hq) he)
  rw [partGaussOp_def, natGaussAncCorners_def, Finset.image_insert, Finset.image_insert,
    Finset.image_insert, Finset.image_singleton, pauliZProd_four_distinct]
  · simp only [pgAncZ_def, mul_assoc]
  all_goals (refine hd _ _ ?_ ?_ ?_ <;>
    first | (simp [natGaussAncCorners_def]; done) | (simp [Prod.ext_iff]; omega))
lemma partGaussOp_mul_self (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (v : ℕ × ℕ) :
    partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v * partGaussOp Qx Qy v = 1 := by
  rw [partGaussOp_def, pgX_def, pgAncZ_def]; exact pauliX_fourZ_mul_self _ _ _ _ _
    (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
    (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
lemma partGaussOp_comm_partGaussOp (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (v₁ v₂ : ℕ × ℕ) :
    Commute (partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v₁)
      (partGaussOp Qx Qy v₂) := by
  rw [partGaussOp_def, partGaussOp_def, pgX_def, pgAncZ_def]
  exact pauliX_fourZ_comm _ _ _ _ _ _ _ _ _ _ (pgAncIdx_ne_pgPhysIdx _ _ _ _)
    (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
    (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
    (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
end PGImplicit2

/-- Partially gauged Hamiltonian $\tilde H_{S_x S_y}$ on `partGaugedSpace Lx Ly Sx Sy`. -/
noncomputable def partGaugedHam (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
      (g⁻¹ : ℂ) • (pgBarePlaquette (torusSiteOfNat Lx Ly p) * pgAncX Qx Qy p)) +
    (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (g⁻¹ : ℂ) • pgBarePlaquette q) +
    (∑ q : TorusSite Lx Ly, (g : ℂ) • pgX q)
lemma partGaugedHam_def (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy]
    (g : ℝ) : partGaugedHam Lx Ly Qx Qy Sx Sy g =
      (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
          (g⁻¹ : ℂ) • (pgBarePlaquette (torusSiteOfNat Lx Ly p) * pgAncX Qx Qy p)) +
        (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (g⁻¹ : ℂ) • pgBarePlaquette q) +
        (∑ q : TorusSite Lx Ly, (g : ℂ) • pgX q) := by rfl
/-- Gauge-sector projector $\widehat P_{G,R} = \prod_{v \in R \setminus \partial R}
\frac{1 + G_v}{2}$ onto $G_v = +1$ (SM III.B, L3364). -/
noncomputable def projPartGauss (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  (pgInteriorVerts Qx Qy Sx Sy).noncommProd (fun v ↦ (1 / 2 : ℂ) • (1 + partGaussOp Qx Qy v))
    (fun v₁ _ v₂ _ _ ↦ commute_half_one_add (partGaussOp_comm_partGaussOp Qx Qy v₁ v₂))
lemma projPartGauss_def (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] :
    projPartGauss Lx Ly Qx Qy Sx Sy =
      (pgInteriorVerts Qx Qy Sx Sy).noncommProd (fun v ↦ (1 / 2 : ℂ) • (1 + partGaussOp Qx Qy v))
        (fun v₁ _ v₂ _ _ ↦ commute_half_one_add (partGaussOp_comm_partGaussOp Qx Qy v₁ v₂)) := by
  rfl

variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {Sx Sy : ℕ}

lemma partGaussOp_mul_projPartGauss {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy] {v : ℕ × ℕ}
    (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) : partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx)
      (Sy := Sy) Qx Qy v * projPartGauss Lx Ly Qx Qy Sx Sy = projPartGauss Lx Ly Qx Qy Sx Sy :=
  mul_noncommProd_half_one_add _ _ (partGaussOp_mul_self Qx Qy) _ hv
/-- **Duality-Defect Hilbert-Space Dimension** (Eq. `eqn:duality_defect_dimension`, L3364):
$\dim(\mathrm{range}(\widehat P_{G,R})) = 2^{L_x L_y + S_x + S_y - 1}$. -/
theorem finrank_range_projPartGauss {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    Module.finrank ℂ (LinearMap.range (projPartGauss Lx Ly Qx Qy Sx Sy)) =
      2 ^ (Lx * Ly + Sx + Sy - 1) := by
  have hcomm : (↑(pgInteriorVerts Qx Qy Sx Sy) : Set (ℕ × ℕ)).Pairwise (Function.onFun Commute
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) v)
        * pauliZProd ((natGaussAncCorners v).image (pgAncIdx Qx Qy))))) :=
    fun v₁ hv₁ v₂ hv₂ _ ↦ commute_half_one_add (by
      rw [← pgX_def, ← partGaussOp_eq_mul_pauliZProd hv₁, ← pgX_def,
        ← partGaussOp_eq_mul_pauliZProd hv₂]; exact partGaussOp_comm_partGaussOp Qx Qy v₁ v₂)
  have heq : projPartGauss Lx Ly Qx Qy Sx Sy = (pgInteriorVerts Qx Qy Sx Sy).noncommProd
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) v)
        * pauliZProd ((natGaussAncCorners v).image (pgAncIdx Qx Qy)))) hcomm := by
    rw [projPartGauss_def]; exact Finset.noncommProd_congr rfl (fun v hv ↦ by
      rw [← pgX_def, ← partGaussOp_eq_mul_pauliZProd hv]) _
  have hinj : Set.InjOn (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))
      (pgInteriorVerts Qx Qy Sx Sy) := (pgPhysIdx_injective Lx Ly Sx Sy).injOn.comp
    ((torusSiteOfNat_injOn_region hQx hQy).mono fun v hv ↦ by
      simp only [Finset.mem_coe, pgInteriorVerts_def, pgRegionVerts_def, Finset.mem_product,
        Finset.mem_Ioo, Finset.mem_Icc] at hv ⊢; omega) (Set.mapsTo_image _ _)
  rw [heq, finrank_range_gaussProj (pgInteriorVerts Qx Qy Sx Sy) _ _ hinj (fun v _ u _ hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨p, _, hp⟩
    exact pgPhysIdx_ne_pgAncIdx Qx Qy (torusSiteOfNat Lx Ly v) p hp.symm) hcomm,
    pgInteriorVerts_def, Finset.card_product, Nat.card_Ioo, Nat.card_Ioo]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (NeZero.pos Sx)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (NeZero.pos Sy)
  rw [ha, hb, show Qx + (a + 1) - Qx - 1 = a by omega, show Qy + (b + 1) - Qy - 1 = b by omega,
    show (a + 1) * (b + 1) = a * b + a + b + 1 by ring]; congr 1; omega
/-- Gauge-invariant dressed Pauli-$\tilde Z_p = \sigma^z_p$ in `partGaugedSpace`. -/
def pgTildeZ (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy := pgAncZ Qx Qy p
/-- Gauge-invariant dressed Pauli-$\tilde X_p$ in `partGaugedSpace` (SM III.B, L3371-3372). -/
def pgTildeX (Qx Qy Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pgAncX Qx Qy p * pauliZProd ((natPlaqCorners p ∩ pgInteriorVerts Qx Qy Sx Sy).image
    (fun v ↦ pgPhysIdx (torusSiteOfNat Lx Ly v)))
lemma pgTildeZ_def (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p = pgAncZ Qx Qy p := by rfl
lemma pgTildeX_def (Qx Qy Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p = pgAncX Qx Qy p * pauliZProd
      ((natPlaqCorners p ∩ pgInteriorVerts Qx Qy Sx Sy).image
        (fun v ↦ pgPhysIdx (torusSiteOfNat Lx Ly v))) := by rfl
private lemma pgTildeX_eq_pauliWord (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p = pauliXProd {pgAncIdx Qx Qy p} *
      pauliZProd ((natPlaqCorners p ∩ pgInteriorVerts Qx Qy Sx Sy).image pgPhysW) := by
  rw [pgTildeX_def, pgAncX_def, pauliXProd_singleton]
lemma pgTildeX_mul_self (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p * pgTildeX Qx Qy Sx Sy p = 1 := by
  rw [pgTildeX_eq_pauliWord]; exact pauliWord_mul_self_of_disjoint
    (Finset.disjoint_iff_inter_eq_empty.mpr
      (singleton_inter_image_empty fun _ _ ↦ pgPhysIdx_ne_pgAncIdx Qx Qy _ p))
lemma pgTildeZ_mul_self (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p * pgTildeZ Qx Qy p = 1 := by
  rw [pgTildeZ_def, pgAncZ_def, ← pauliZProd_singleton, pauliZProd_mul_self]
lemma pgTildeX_comm_pgTildeX (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p₁ p₂ : ℕ × ℕ) :
    Commute (pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p₁) (pgTildeX Qx Qy Sx Sy p₂) := by
  rw [pgTildeX_eq_pauliWord, pgTildeX_eq_pauliWord]; exact commute_disjointPauliWord (by
    rw [singleton_inter_image_empty fun _ _ ↦ pgPhysIdx_ne_pgAncIdx Qx Qy _ p₁,
      singleton_inter_image_empty fun _ _ ↦ pgPhysIdx_ne_pgAncIdx Qx Qy _ p₂])
lemma pgTildeZ_comm_pgTildeZ (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p₁ p₂ : ℕ × ℕ) :
    Commute (pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p₁)
      (pgTildeZ Qx Qy p₂) := by
  rw [pgTildeZ_def, pgTildeZ_def, pgAncZ_def, pgAncZ_def]
  simp only [Commute, SemiconjBy, Module.End.mul_eq_comp]; exact pauliZOp_comp_pauliZOp_comm _ _
lemma pgTildeX_mul_pgTildeZ_same (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p : ℕ × ℕ) :
    pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p * pgTildeZ Qx Qy p =
      -(pgTildeZ Qx Qy p * pgTildeX Qx Qy Sx Sy p) := by
  rw [pgTildeX_eq_pauliWord, pgTildeZ_def, pgAncZ_def]
  exact pauliXSingleton_mul_pauliZProd_anticomm _ _
lemma pgTildeX_comm_pgTildeZ_of_ne {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy] {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ pgPlaqSites Qx Qy Sx Sy) (hp₂ : p₂ ∈ pgPlaqSites Qx Qy Sx Sy) (hne : p₁ ≠ p₂) :
    Commute (pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p₁) (pgTildeZ Qx Qy p₂) := by
  rw [pgTildeX_eq_pauliWord, pgTildeZ_def, pgAncZ_def, ← pauliZProd_singleton,
    ← one_mul (pauliZProd {pgAncIdx Qx Qy p₂}), ← pauliXProd_empty]
  have hne' : pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p₁ ≠ pgAncIdx Qx Qy p₂ :=
    fun h ↦ hne (pgAncIdx_injOn Qx Qy Sx Sy hp₁ hp₂ h)
  refine commute_disjointPauliWord ?_
  have hinter : ({pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p₁} : Finset _) ∩
      {pgAncIdx Qx Qy p₂} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    simp only [Finset.mem_inter, Finset.mem_singleton] at hk
    exact hne' (hk.1.symm.trans hk.2)
  rw [hinter, Finset.empty_inter]
lemma pgTildeZ_comm_partGaussOp (Qx Qy : ℕ) [NeZero Sx] [NeZero Sy] (p v : ℕ × ℕ) :
    Commute (pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy p)
      (partGaussOp Qx Qy v) := by
  rw [pgTildeZ_def, partGaussOp_def, pgX_def, pgAncZ_def]
  exact pauliZ_comm_pauliX_fourZ _ _ _ _ _ _ (pgAncIdx_ne_pgPhysIdx _ _ _ _)
private lemma pgPlaqAnc_inter_card_eq {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) {p v : ℕ × ℕ}
    (hp : p ∈ pgPlaqSites Qx Qy Sx Sy) (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ natPlaqCorners p) (hvS : v ∈ natPlaqCorners p → v ∈ S) :
    (({pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p} : Finset _) ∩
        ((natGaussAncCorners v).image (pgAncIdx Qx Qy))).card =
      (({pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) v} : Finset _) ∩
        (S.image pgPhysW)).card := by
  have hvR : v ∈ pgRegionVerts Qx Qy Sx Sy := by
    simp only [pgInteriorVerts_def, pgRegionVerts_def, Finset.mem_product, Finset.mem_Ioo,
      Finset.mem_Icc] at hv ⊢; omega
  have hv12 : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
    simp only [pgInteriorVerts_def, Finset.mem_product, Finset.mem_Ioo] at hv; omega
  rw [singleton_inter_image_of_injOn hp (natGaussAncCorners_subset_pgPlaqSites hv)
    (pgAncIdx_injOn Qx Qy Sx Sy), singleton_inter_image_of_injOn (f := pgPhysW) hvR
    (hS.trans (natPlaqCorners_subset_pgRegionVerts hp))
    (fun _ h₁ _ h₂ h ↦ torusSiteOfNat_injOn_region hQx hQy h₁ h₂ (pgPhysIdx_inj.mp h))]
  by_cases hvp : v ∈ natPlaqCorners p
  · simp [hvS hvp, (mem_natPlaqCorners_iff_mem_natGaussAncCorners hv12.1 hv12.2).mp hvp]
  · simp [show v ∉ S from fun h ↦ hvp (hS h),
      mt (mem_natPlaqCorners_iff_mem_natGaussAncCorners hv12.1 hv12.2).mpr hvp]
lemma pgTildeX_comm_partGaussOp {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {p v : ℕ × ℕ} (hp : p ∈ pgPlaqSites Qx Qy Sx Sy) (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) :
    Commute (pgTildeX (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p) (partGaussOp Qx Qy v) := by
  rw [pgTildeX_eq_pauliWord, partGaussOp_eq_mul_pauliZProd hv, pgX_def, ← pauliXProd_singleton]
  exact commute_disjointPauliWord (pgPlaqAnc_inter_card_eq hQx hQy hp hv
    Finset.inter_subset_left (fun hvp ↦ Finset.mem_inter.mpr ⟨hvp, hv⟩))
lemma partGaussOp_comm_partGaugedHam {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {v : ℕ × ℕ} (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) (g : ℝ) :
    Commute (partGaussOp (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v)
      (partGaugedHam Lx Ly Qx Qy Sx Sy g) := by
  rw [partGaugedHam_def]; refine Commute.add_right (Commute.add_right ?_ ?_) ?_
  · rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ (Commute.smul_right ?_ _).eq
    rw [pgBarePlaquette_def, pgAncX_def, ← pauliXProd_singleton,
      pauliZProd_mul_pauliXProd_of_disjoint (singleton_inter_image_empty (f := pgPhysIdx)
        fun _ _ ↦ pgPhysIdx_ne_pgAncIdx _ _ _ _), ← image_natPlaqCorners_torusSiteOfNat,
      Finset.image_image, partGaussOp_eq_mul_pauliZProd hv, pgX_def, ← pauliXProd_singleton]
    exact (commute_disjointPauliWord (pgPlaqAnc_inter_card_eq hQx hQy hp hv
      Finset.Subset.rfl id)).symm
  · rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ (Commute.smul_right ?_ _).eq
    rw [partGaussOp_eq_mul_pauliZProd hv, pgX_def, pgBarePlaquette_def, ← pauliXProd_singleton]
    have hdisj : torusSiteOfNat Lx Ly v ∉ plaquetteCorners q := fun hmem ↦ by
      have hv12 : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
        simp only [pgInteriorVerts_def, Finset.mem_product, Finset.mem_Ioo] at hv; omega
      have himg : (natGaussAncCorners v).image (torusSiteOfNat Lx Ly) =
          gaussAncCorners (torusSiteOfNat Lx Ly v) := by
        simp only [natGaussAncCorners_def, gaussAncCorners_def, torusSiteOfNat_def,
          Finset.image_insert, Finset.image_singleton, Prod.mk_sub_mk, Nat.cast_sub hv12.1,
          Nat.cast_sub hv12.2, Nat.cast_one, sub_zero]
      rw [mem_plaquetteCorners_iff_mem_gaussAncCorners, ← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      exact (Finset.mem_sdiff.mp hq).2
        (Finset.mem_image_of_mem _ (natGaussAncCorners_subset_pgPlaqSites hv hp))
    rw [← one_mul (pauliZProd ((plaquetteCorners q).image pgPhysIdx)), ← pauliXProd_empty]
    have he : ({pgPhysIdx (Sx := Sx) (Sy := Sy) (torusSiteOfNat Lx Ly v)} : Finset _) ∩
        (plaquetteCorners q).image pgPhysIdx = ∅ :=
      singleton_inter_image_empty fun w hw heq ↦ hdisj ((pgPhysIdx_inj.mp heq).symm ▸ hw)
    exact commute_disjointPauliWord (by simp [he])
  · rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ (Commute.smul_right (by
      rw [partGaussOp_def, pgX_def, pgAncZ_def]; exact pauliX_comm_pauliX_fourZ _ _ _ _ _ _
        (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
        (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)) _).eq
lemma pgBarePlaquette_mul_pgAncX_eq {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) {p : ℕ × ℕ} (hp : p ∈ pgPlaqSites Qx Qy Sx Sy) :
    pgBarePlaquette (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) (torusSiteOfNat Lx Ly p) *
        pgAncX Qx Qy p = pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p := by
  let sInt := (natPlaqCorners p ∩ pgInteriorVerts Qx Qy Sx Sy).image
    (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))
  let sBdy := (natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy).image
    (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))
  have hinj : Set.InjOn (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))
      (pgRegionVerts Qx Qy Sx Sy) :=
    (pgPhysIdx_injective Lx Ly Sx Sy).injOn.comp (torusSiteOfNat_injOn_region hQx hQy)
      (Set.mapsTo_image _ _)
  have hsub := natPlaqCorners_subset_pgRegionVerts hp
  have hdisj : Disjoint sInt sBdy := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rcases Finset.mem_image.mp hk1 with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨v₂, hv₂, hv12⟩
    rw [hinj (hsub (Finset.mem_inter.mp hv₂).1) (hsub (Finset.mem_inter.mp hv₁).1) hv12] at hv₂
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv₂).2).2 (Finset.mem_inter.mp hv₁).2
  have hunion :
      symmDiff sInt sBdy = (plaquetteCorners (torusSiteOfNat Lx Ly p)).image pgPhysIdx := by
    rw [hdisj.symmDiff_eq_sup]; change sInt ∪ sBdy = _
    rw [← Finset.image_union, ← image_natPlaqCorners_torusSiteOfNat, Finset.image_image]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, pgBoundaryVerts_def,
      Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
      if hi : v ∈ pgInteriorVerts Qx Qy Sx Sy then Or.inl ⟨hv, hi⟩ else Or.inr ⟨hv, hsub hv, hi⟩⟩
  rw [pgBarePlaquette_def, pgAncX_def, pgTildeX_def, pgAncX_def, pgBoundaryZProd_def,
    ← pauliXProd_singleton (pgAncIdx Qx Qy p), pauliZProd_mul_pauliXProd_of_disjoint
      (singleton_inter_image_empty (f := pgPhysIdx) fun _ _ ↦ pgPhysIdx_ne_pgAncIdx _ _ _ _),
    pauliXProd_singleton, mul_assoc (pauliXOp _)]
  change pauliXOp (pgAncIdx Qx Qy p) *
      pauliZProd ((plaquetteCorners (torusSiteOfNat Lx Ly p)).image pgPhysIdx) =
    pauliXOp (pgAncIdx Qx Qy p) * (pauliZProd sInt * pauliZProd sBdy)
  rw [pauliZProd_mul, hunion]
lemma pgX_mul_projPartGauss {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy] {v : ℕ × ℕ}
    (hv : v ∈ pgInteriorVerts Qx Qy Sx Sy) :
    pgX (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) (torusSiteOfNat Lx Ly v) *
        projPartGauss Lx Ly Qx Qy Sx Sy =
      (pgTildeZ Qx Qy v * pgTildeZ Qx Qy (v.1 - 1, v.2) *
        pgTildeZ Qx Qy (v.1, v.2 - 1) * pgTildeZ Qx Qy (v.1 - 1, v.2 - 1)) *
        projPartGauss Lx Ly Qx Qy Sx Sy := by
  have hZs : (pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v *
      pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
      pgTildeZ Qx Qy (v.1 - 1, v.2 - 1)) * partGaussOp Qx Qy v =
      pgX (torusSiteOfNat Lx Ly v) := by
    rw [pgTildeZ_def, partGaussOp_def, pgX_def, pgAncZ_def]
    exact fourZ_mul_pauliX_fourZ _ _ _ _ _ (pgAncIdx_ne_pgPhysIdx _ _ _ _)
      (pgAncIdx_ne_pgPhysIdx _ _ _ _) (pgAncIdx_ne_pgPhysIdx _ _ _ _)
      (pgAncIdx_ne_pgPhysIdx _ _ _ _)
  have hG := congr_arg ((pgTildeZ (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy v *
    pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
    pgTildeZ Qx Qy (v.1 - 1, v.2 - 1)) * ·) (partGaussOp_mul_projPartGauss hv)
  rwa [← mul_assoc, hZs] at hG
end PGOperators

/-- Projected partial-gauged Hamiltonian $H^{\mathrm{gauged}}_{S_x S_y}$ on
`partGaugedSpace Lx Ly Sx Sy` (Eq. `eqn:gauged_rectangular_region_hamiltonian`). -/
noncomputable def partGaugedProjHam (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
      (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
    (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (g⁻¹ : ℂ) • pgBarePlaquette q) +
    (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
      pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
      pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
    (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q)
lemma partGaugedProjHam_def (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) : partGaugedProjHam Lx Ly Qx Qy Sx Sy g =
      (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
          (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
        (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (g⁻¹ : ℂ) • pgBarePlaquette q) +
        (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
          pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
          pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
        (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q) := by rfl

section PGOperators2
variable {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {Sx Sy : ℕ}
/-- Gauge-projection identity for the partially gauged rectangle Hamiltonian
(Eq. `eqn:gauged_rectangular_region_hamiltonian`, L3495-3496). -/
theorem partGaugedHam_mul_projPartGauss {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (g : ℝ) :
    partGaugedHam Lx Ly Qx Qy Sx Sy g * projPartGauss Lx Ly Qx Qy Sx Sy =
      partGaugedProjHam Lx Ly Qx Qy Sx Sy g * projPartGauss Lx Ly Qx Qy Sx Sy := by
  rw [partGaugedHam_def, partGaugedProjHam_def]; simp only [add_mul, Finset.sum_mul, smul_mul_assoc]
  have h1 : (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, (g⁻¹ : ℂ) •
        (pgBarePlaquette (torusSiteOfNat Lx Ly p) * pgAncX Qx Qy p *
          projPartGauss Lx Ly Qx Qy Sx Sy)) = ∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
      (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p *
        projPartGauss Lx Ly Qx Qy Sx Sy) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [pgBarePlaquette_mul_pgAncX_eq hQx hQy hp]
  have hinjInt : Set.InjOn (torusSiteOfNat Lx Ly) (pgInteriorVerts Qx Qy Sx Sy) :=
    (torusSiteOfNat_injOn_region hQx hQy).mono fun v hv ↦ by
      simp only [Finset.mem_coe, pgInteriorVerts_def, pgRegionVerts_def, Finset.mem_product,
        Finset.mem_Ioo, Finset.mem_Icc] at hv ⊢; omega
  have hsplitX : (∑ q : TorusSite Lx Ly, (g : ℂ) •
        (pgX (Sx := Sx) (Sy := Sy) q * projPartGauss Lx Ly Qx Qy Sx Sy)) =
      (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
        pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
        pgTildeZ Qx Qy (v.1 - 1, v.2 - 1) * projPartGauss Lx Ly Qx Qy Sx Sy)) +
      (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy,
        (g : ℂ) • (pgX q * projPartGauss Lx Ly Qx Qy Sx Sy)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (pgIntTorusVerts Lx Ly Qx Qy Sx Sy)),
      pgIntTorusVerts_def, Finset.sum_image (fun _ hv₁ _ hv₂ h ↦ hinjInt hv₁ hv₂ h),
      add_comm (∑ x ∈ Finset.univ \ _, _)]
    congr 1; exact Finset.sum_congr rfl fun v hv ↦ by rw [pgX_mul_projPartGauss hv]
  rw [h1, hsplitX]; simp only [add_assoc]
private lemma mem_inter_pgBoundaryVerts {Qx Qy Sx Sy : ℕ} {p v : ℕ × ℕ} :
    v ∈ natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy ↔
      (v = p ∨ v = (p.1 + 1, p.2) ∨ v = (p.1, p.2 + 1) ∨ v = (p.1 + 1, p.2 + 1)) ∧
        ((Qx ≤ v.1 ∧ v.1 ≤ Qx + Sx) ∧ (Qy ≤ v.2 ∧ v.2 ≤ Qy + Sy)) ∧
        ¬ ((Qx < v.1 ∧ v.1 < Qx + Sx) ∧ (Qy < v.2 ∧ v.2 < Qy + Sy)) := by
  simp only [natPlaqCorners_def, pgBoundaryVerts_def, pgRegionVerts_def, pgInteriorVerts_def,
    Finset.mem_inter, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo,
    Finset.mem_insert, Finset.mem_singleton]
private lemma pgPhysIdx_torus_ne {Qx Qy : ℕ} (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {p a b : ℕ × ℕ} (ha : a ∈ natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy)
    (hb : b ∈ natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy) (hab : a ≠ b) :
    pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) a ≠ pgPhysW b := fun h ↦
  hab (torusSiteOfNat_injOn_region hQx hQy (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).2).1 (pgPhysIdx_inj.mp h))
private lemma pgBoundaryZProd_eq_two {Qx Qy : ℕ} (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {p a b : ℕ × ℕ} (hinter : natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy = {a, b})
    (hab : a ≠ b) : pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p =
      pgZ (torusSiteOfNat Lx Ly a) * pgZ (torusSiteOfNat Lx Ly b) := by
  have hm : ∀ x ∈ ({a, b} : Finset _), x ∈ natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy :=
    fun x hx ↦ hinter ▸ hx
  have hne := pgPhysIdx_torus_ne (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) hQx hQy
    (hm _ (by simp)) (hm _ (by simp)) hab
  rw [pgBoundaryZProd_def, hinter, Finset.image_insert, Finset.image_singleton,
    pauliZProd_insert_of_notMem _ _ (by simp [hne]), pauliZProd_singleton, pgZ_def, pgZ_def]
private lemma pgBoundaryZProd_eq_three {Qx Qy : ℕ} (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {p a b c : ℕ × ℕ} (hinter : natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p = pgZ (torusSiteOfNat Lx Ly a) *
      pgZ (torusSiteOfNat Lx Ly b) * pgZ (torusSiteOfNat Lx Ly c) := by
  have hm : ∀ x ∈ ({a, b, c} : Finset _), x ∈ natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy :=
    fun x hx ↦ hinter ▸ hx
  have h1 := pgPhysIdx_torus_ne (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) hQx hQy
    (hm _ (by simp)) (hm _ (by simp)) hab
  have h2 := pgPhysIdx_torus_ne (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) hQx hQy
    (hm _ (by simp)) (hm _ (by simp)) hac
  have h3 := pgPhysIdx_torus_ne (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) hQx hQy
    (hm _ (by simp)) (hm _ (by simp)) hbc
  rw [pgBoundaryZProd_def, hinter, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    pauliZProd_insert_of_notMem _ _ (by simp [h1, h2]),
    pauliZProd_insert_of_notMem _ _ (by simp [h3]), pauliZProd_singleton, ← mul_assoc,
    pgZ_def, pgZ_def, pgZ_def]
lemma pgBoundaryZProd_interior {Qx Qy : ℕ} {p : ℕ × ℕ}
    (hx1 : Qx < p.1) (hx2 : p.1 + 1 < Qx + Sx) (hy1 : Qy < p.2) (hy2 : p.2 + 1 < Qy + Sy) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy p = 1 := by
  have hinter : natPlaqCorners p ∩ pgBoundaryVerts Qx Qy Sx Sy = ∅ := by
    ext v; simp only [mem_inter_pgBoundaryVerts, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl | rfl | rfl, _, h⟩ <;> exact h ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [pgBoundaryZProd_def, hinter, Finset.image_empty, pauliZProd_empty]
/-- Bottom-left corner defect term $\tilde X_{\bar Q_x, \bar Q_y} Z_{Q_x,Q_y} Z_{Q_x+1,Q_y}
Z_{Q_x,Q_y+1}$ (Eq. `eq.D-defect` L604, Eq. `eqn:delta_H_QxQy_open` L3626). -/
lemma pgBoundaryZProd_bottomLeft {Qx Qy : ℕ} (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx, Qy) =
      pgZ (torusSiteOfNat Lx Ly (Qx, Qy)) * pgZ (torusSiteOfNat Lx Ly (Qx + 1, Qy)) *
        pgZ (torusSiteOfNat Lx Ly (Qx, Qy + 1)) :=
  pgBoundaryZProd_eq_three hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega) (by simp) (by simp)
    (by simp [Prod.ext_iff])
/-- Bottom-edge defect term $Z_{i,Q_y} Z_{i+1,Q_y}$ (Eq. `eq.D-defect` L605). -/
lemma pgBoundaryZProd_bottomEdge {Qx Qy i : ℕ} (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (hi1 : Qx < i) (hi2 : i + 1 < Qx + Sx) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (i, Qy) =
      pgZ (torusSiteOfNat Lx Ly (i, Qy)) * pgZ (torusSiteOfNat Lx Ly (i + 1, Qy)) :=
  pgBoundaryZProd_eq_two hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega) (by simp)
/-- Left-edge defect term $Z_{Q_x,j} Z_{Q_x,j+1}$ (Eq. `eq.D-defect` L606). -/
lemma pgBoundaryZProd_leftEdge {Qx Qy j : ℕ} (hSx : 2 ≤ Sx)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (hj1 : Qy < j) (hj2 : j + 1 < Qy + Sy) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx, j) =
      pgZ (torusSiteOfNat Lx Ly (Qx, j)) * pgZ (torusSiteOfNat Lx Ly (Qx, j + 1)) :=
  pgBoundaryZProd_eq_two hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega) (by simp)
lemma pgBoundaryZProd_bottomRight {Qx Qy : ℕ} (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx + Sx - 1, Qy) =
      pgZ (torusSiteOfNat Lx Ly (Qx + Sx - 1, Qy)) * pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy)) *
        pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + 1)) :=
  pgBoundaryZProd_eq_three hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]) (by simp)
lemma pgBoundaryZProd_topLeft {Qx Qy : ℕ} (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx, Qy + Sy - 1) =
      pgZ (torusSiteOfNat Lx Ly (Qx, Qy + Sy - 1)) * pgZ (torusSiteOfNat Lx Ly (Qx, Qy + Sy)) *
        pgZ (torusSiteOfNat Lx Ly (Qx + 1, Qy + Sy)) :=
  pgBoundaryZProd_eq_three hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]) (by simp)
lemma pgBoundaryZProd_topRight {Qx Qy : ℕ} (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx + Sx - 1, Qy + Sy - 1) =
      pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + Sy - 1)) *
        pgZ (torusSiteOfNat Lx Ly (Qx + Sx - 1, Qy + Sy)) *
        pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + Sy)) :=
  pgBoundaryZProd_eq_three hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
    (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]; omega)
    (by simp [Prod.ext_iff]; omega)
lemma pgBoundaryZProd_topEdge {Qx Qy i : ℕ} (hSy : 2 ≤ Sy)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (hi1 : Qx < i) (hi2 : i + 1 < Qx + Sx) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (i, Qy + Sy - 1) =
      pgZ (torusSiteOfNat Lx Ly (i, Qy + Sy)) * pgZ (torusSiteOfNat Lx Ly (i + 1, Qy + Sy)) :=
  pgBoundaryZProd_eq_two hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega) (by simp)
lemma pgBoundaryZProd_rightEdge {Qx Qy j : ℕ} (hSx : 2 ≤ Sx)
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (hj1 : Qy < j) (hj2 : j + 1 < Qy + Sy) :
    pgBoundaryZProd (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy (Qx + Sx - 1, j) =
      pgZ (torusSiteOfNat Lx Ly (Qx + Sx, j)) * pgZ (torusSiteOfNat Lx Ly (Qx + Sx, j + 1)) :=
  pgBoundaryZProd_eq_two hQx hQy (by ext ⟨x, y⟩; simp only [mem_inter_pgBoundaryVerts,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega) (by simp)
private lemma sum_Ico_split_two {M : Type*} [AddCommMonoid M] (a S : ℕ) (hS : 2 ≤ S) (f : ℕ → M) :
    ∑ k ∈ Finset.Ico a (a + S), f k =
      f a + (∑ k ∈ Finset.Ioo a (a + S - 1), f k) + f (a + S - 1) := by
  have h1 : Finset.Ico a (a + S) = insert a (insert (a + S - 1) (Finset.Ioo a (a + S - 1))) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]; abel
/-- Closed 4-corner, 4-edge defect-line decomposition of the gauged rectangle plaquette sum
for $S_x, S_y \ge 2$ (SM III.B Eq. `eqn:delta_H_QxQy` & `eq.D-defect`). -/
theorem sum_pgPlaqSites_defect_decomp {M : Type*} [AddCommMonoid M]
    (Qx Qy Sx Sy : ℕ) (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy) (f : ℕ × ℕ → M) :
    ∑ p ∈ pgPlaqSites Qx Qy Sx Sy, f p =
      (∑ p ∈ Finset.Ioo Qx (Qx + Sx - 1) ×ˢ Finset.Ioo Qy (Qy + Sy - 1), f p) +
        (f (Qx, Qy) + (∑ i ∈ Finset.Ioo Qx (Qx + Sx - 1), f (i, Qy)) +
          (∑ j ∈ Finset.Ioo Qy (Qy + Sy - 1), f (Qx, j))) +
        (f (Qx + Sx - 1, Qy) + f (Qx, Qy + Sy - 1) + f (Qx + Sx - 1, Qy + Sy - 1) +
          (∑ i ∈ Finset.Ioo Qx (Qx + Sx - 1), f (i, Qy + Sy - 1)) +
          (∑ j ∈ Finset.Ioo Qy (Qy + Sy - 1), f (Qx + Sx - 1, j))) := by
  rw [pgPlaqSites_def, Finset.sum_product, sum_Ico_split_two Qx Sx hSx]
  simp only [sum_Ico_split_two Qy Sy hSy, Finset.sum_add_distrib]; rw [← Finset.sum_product']; abel
/-- Explicit bulk-plus-defect-line expansion of the gauged plaquette sum inside
`partGaugedProjHam` (`eq.D-defect` L604-606 and repaired Eq. `eqn:delta_H_QxQy_open` L3627). -/
theorem partGaugedProjHam_plaqSum_decomp {Qx Qy : ℕ} [NeZero Sx] [NeZero Sy]
    (hSx : 2 ≤ Sx) (hSy : 2 ≤ Sy) (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly) (g : ℝ) :
    (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
        (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) =
      (∑ p ∈ Finset.Ioo Qx (Qx + Sx - 1) ×ˢ Finset.Ioo Qy (Qy + Sy - 1),
          (g⁻¹ : ℂ) • pgTildeX Qx Qy Sx Sy p) +
        ((g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (Qx, Qy) * pgZ (torusSiteOfNat Lx Ly (Qx, Qy)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + 1, Qy)) * pgZ (torusSiteOfNat Lx Ly (Qx, Qy + 1))) +
          (∑ i ∈ Finset.Ioo Qx (Qx + Sx - 1), (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (i, Qy) *
            pgZ (torusSiteOfNat Lx Ly (i, Qy)) * pgZ (torusSiteOfNat Lx Ly (i + 1, Qy)))) +
          (∑ j ∈ Finset.Ioo Qy (Qy + Sy - 1), (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (Qx, j) *
            pgZ (torusSiteOfNat Lx Ly (Qx, j)) * pgZ (torusSiteOfNat Lx Ly (Qx, j + 1))))) +
        ((g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (Qx + Sx - 1, Qy) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx - 1, Qy)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + 1))) +
          (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (Qx, Qy + Sy - 1) *
            pgZ (torusSiteOfNat Lx Ly (Qx, Qy + Sy - 1)) *
            pgZ (torusSiteOfNat Lx Ly (Qx, Qy + Sy)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + 1, Qy + Sy))) +
          (g⁻¹ : ℂ) • (pgTildeX Qx Qy Sx Sy (Qx + Sx - 1, Qy + Sy - 1) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + Sy - 1)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx - 1, Qy + Sy)) *
            pgZ (torusSiteOfNat Lx Ly (Qx + Sx, Qy + Sy))) +
          (∑ i ∈ Finset.Ioo Qx (Qx + Sx - 1), (g⁻¹ : ℂ) •
            (pgTildeX Qx Qy Sx Sy (i, Qy + Sy - 1) * pgZ (torusSiteOfNat Lx Ly (i, Qy + Sy)) *
              pgZ (torusSiteOfNat Lx Ly (i + 1, Qy + Sy)))) +
          (∑ j ∈ Finset.Ioo Qy (Qy + Sy - 1), (g⁻¹ : ℂ) •
            (pgTildeX Qx Qy Sx Sy (Qx + Sx - 1, j) * pgZ (torusSiteOfNat Lx Ly (Qx + Sx, j)) *
              pgZ (torusSiteOfNat Lx Ly (Qx + Sx, j + 1))))) := by
  rw [sum_pgPlaqSites_defect_decomp Qx Qy Sx Sy hSx hSy,
    pgBoundaryZProd_bottomLeft hSx hSy hQx hQy, pgBoundaryZProd_bottomRight hSx hSy hQx hQy,
    pgBoundaryZProd_topLeft hSx hSy hQx hQy, pgBoundaryZProd_topRight hSx hSy hQx hQy]
  simp only [mul_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_)
    ?_)) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_)
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_product, Finset.mem_Ioo] at hp
    rw [pgBoundaryZProd_interior hp.1.1 (by omega) hp.2.1 (by omega), mul_one]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; simp only [Finset.mem_Ioo] at hi
    rw [pgBoundaryZProd_bottomEdge hSy hQx hQy hi.1 (by omega), ← mul_assoc]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [Finset.mem_Ioo] at hj
    rw [pgBoundaryZProd_leftEdge hSx hQx hQy hj.1 (by omega), ← mul_assoc]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; simp only [Finset.mem_Ioo] at hi
    rw [pgBoundaryZProd_topEdge hSy hQx hQy hi.1 (by omega), ← mul_assoc]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [Finset.mem_Ioo] at hj
    rw [pgBoundaryZProd_rightEdge hSx hQx hQy hj.1 (by omega), ← mul_assoc]

end PGOperators2

end PartialGaugingRectangle


end Papers.arxiv_2512_21436
