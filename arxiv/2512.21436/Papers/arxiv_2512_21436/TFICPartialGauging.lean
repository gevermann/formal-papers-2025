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
# 1D Transverse-Field Ising Chain Partial Gauging and Duality Defect

Formalizes the finite-chain partial-gauging defect construction in `arXiv:2512.21436v1`
(`NEW-PRL.tex` L1309–1321):

- Partial-gauging space `tficPgSpace L S := QubitSpace (L + S)` with $L$ matter qubits and $S$
  gauge-link ancillas.
- Local Gauss-law generators `tficPgGaussOp`, gauge projector `projTficPgGauss`, and
  gauge-reduced Hilbert-space dimension `finrank_range_projTficPgGauss` (`2 ^ (L + 1)`).
- Gauge-invariant dressed operators `tficPgHatX`, `tficPgHatZ`, commutation with `tficPgHam`, and
  the projected duality-defect Hamiltonian identity `tficPgHam_mul_projTficPgGauss`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

private lemma zmod_natCast_eq_iff_lt {L a b : ℕ} (ha : a < L) (hb : b < L) :
    ((a : ZMod L) = (b : ZMod L)) ↔ a = b :=
  ⟨fun h ↦ by
    have hv := congr_arg ZMod.val h; have : NeZero L := ⟨by omega⟩
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv, fun h ↦ congrArg Nat.cast h⟩

private lemma pauliZ_comm_pauliX_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Commute (pauliZOp a) (pauliXOp b) := by
  rw [Commute, SemiconjBy, ← pauliZProd_singleton, ← pauliXProd_singleton,
    pauliZProd_mul_pauliXProd_of_disjoint (by simp [hab])]

private lemma pauliX_comm_pauliZ_of_ne' {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Commute (pauliXOp a) (pauliZOp b) :=
  (pauliZ_comm_pauliX_of_ne hab.symm).symm

private lemma pauliZ_sq {n : ℕ} (a : Fin n) : pauliZOp a * pauliZOp a = 1 := by
  rw [← pauliZProd_singleton, pauliZProd_mul_self]

private lemma pauliX_sq {n : ℕ} (a : Fin n) : pauliXOp a * pauliXOp a = 1 := by
  rw [← pauliXProd_singleton, pauliXProd_mul_self]

section PartialGaugingTFIC

/-- Partially gauged 1D TFIC Hilbert space `tficPgSpace L S := QubitSpace (L + S)` with $L$
matter sites and $S$ gauge links (`NEW-PRL.tex` L1309–1321). -/
abbrev tficPgSpace (L S : ℕ) := QubitSpace (L + S)
/-- Matter-site qubit index $q \in \mathbb{Z}_L$ in `tficPgSpace L S`. -/
def tficPgMatterIdx {L S : ℕ} [NeZero L] (q : ZMod L) : Fin (L + S) :=
  finSumFinEquiv (Sum.inl (zmodEquivFin L q))
/-- Gauge-link ancilla qubit index $\bar q$ ($Q \le q < Q + S$) in `tficPgSpace L S`. -/
def tficPgLinkIdx {L : ℕ} (Q : ℕ) {S : ℕ} [NeZero S] (q : ℕ) : Fin (L + S) :=
  finSumFinEquiv (Sum.inr ⟨(q - Q) % S, Nat.mod_lt _ (NeZero.pos S)⟩)
lemma tficPgMatterIdx_injective (L S : ℕ) [NeZero L] :
    Function.Injective (tficPgMatterIdx (L := L) (S := S)) :=
  finSumFinEquiv.injective.comp (Sum.inl_injective.comp (zmodEquivFin L).injective)
@[simp] lemma tficPgMatterIdx_inj {L S : ℕ} [NeZero L] {q₁ q₂ : ZMod L} :
    tficPgMatterIdx (S := S) q₁ = tficPgMatterIdx (S := S) q₂ ↔ q₁ = q₂ :=
  (tficPgMatterIdx_injective L S).eq_iff
@[simp] lemma tficPgMatterIdx_ne_linkIdx {L : ℕ} (Q : ℕ) {S : ℕ} [NeZero L] [NeZero S]
    (q₁ : ZMod L) (q₂ : ℕ) : tficPgMatterIdx (S := S) q₁ ≠ tficPgLinkIdx Q q₂ := fun h ↦ by
  cases finSumFinEquiv.injective h
@[simp] lemma tficPgLinkIdx_ne_matterIdx {L : ℕ} (Q : ℕ) {S : ℕ} [NeZero L] [NeZero S]
    (q₁ : ℕ) (q₂ : ZMod L) : tficPgLinkIdx (L := L) Q (S := S) q₁ ≠ tficPgMatterIdx q₂ :=
  (tficPgMatterIdx_ne_linkIdx Q q₂ q₁).symm
lemma tficPgLinkIdx_injOn (L Q S : ℕ) [NeZero S] :
    Set.InjOn (tficPgLinkIdx (L := L) Q (S := S)) (Finset.Ico Q (Q + S)) := by
  rintro a ha b hb heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
  have h1 := congr_arg Fin.val (Sum.inr.inj (finSumFinEquiv.injective heq))
  dsimp only at h1; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
private lemma tficPgMatterIdx_injOn_Ico (L Q S m : ℕ) [NeZero L] (hm : m ≤ L) :
    Set.InjOn (fun v : ℕ ↦ tficPgMatterIdx (L := L) (S := S) (v : ZMod L)) (Finset.Ico Q m) := by
  rintro a ha b hb heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
  rwa [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt (by omega) (by omega)] at heq

section PartialGaugingOperators
variable {L S : ℕ}
/-- Matter Pauli-$X_q$ on `tficPgSpace L S`. -/
def tficPgMatterX [NeZero L] (q : ZMod L) : tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  pauliXOp (tficPgMatterIdx q)
/-- Matter Pauli-$Z_q$ on `tficPgSpace L S`. -/
def tficPgMatterZ [NeZero L] (q : ZMod L) : tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  pauliZOp (tficPgMatterIdx q)
/-- Link gauge Pauli-$\tilde X_{\bar q}$ on `tficPgSpace L S`. -/
def tficPgLinkX (Q : ℕ) [NeZero S] (q : ℕ) : tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  pauliXOp (tficPgLinkIdx Q q)
/-- Link gauge Pauli-$\tilde Z_{\bar q}$ on `tficPgSpace L S`. -/
def tficPgLinkZ (Q : ℕ) [NeZero S] (q : ℕ) : tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  pauliZOp (tficPgLinkIdx Q q)
lemma tficPgMatterX_def [NeZero L] (q : ZMod L) :
    tficPgMatterX (S := S) q = pauliXOp (tficPgMatterIdx q) := by rfl
lemma tficPgMatterZ_def [NeZero L] (q : ZMod L) :
    tficPgMatterZ (S := S) q = pauliZOp (tficPgMatterIdx q) := by rfl
lemma tficPgLinkX_def (Q : ℕ) [NeZero S] (q : ℕ) :
    tficPgLinkX (L := L) Q (S := S) q = pauliXOp (tficPgLinkIdx Q q) := by rfl
lemma tficPgLinkZ_def (Q : ℕ) [NeZero S] (q : ℕ) :
    tficPgLinkZ (L := L) Q (S := S) q = pauliZOp (tficPgLinkIdx Q q) := by rfl
end PartialGaugingOperators

/-- Local Gauss-law generator $G_q = \tilde Z_{\bar q - 1} \sigma^x_q \tilde Z_{\bar q}$
($Q < q < Q + S$, `NEW-PRL.tex` L1310). -/
def tficPgGaussOp (L Q S : ℕ) [NeZero L] [NeZero S] (q : ℕ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  tficPgLinkZ Q (q - 1) * tficPgMatterX (q : ZMod L) * tficPgLinkZ Q q
lemma tficPgGaussOp_def (L Q S : ℕ) [NeZero L] [NeZero S] (q : ℕ) : tficPgGaussOp L Q S q =
    tficPgLinkZ Q (q - 1) * tficPgMatterX (q : ZMod L) * tficPgLinkZ Q q := by rfl
private lemma tficPgGaussOp_eq_pauliWord {L Q S : ℕ} [NeZero L] [NeZero S] {q : ℕ}
    (hq : q ∈ Finset.Ioo Q (Q + S)) : tficPgGaussOp L Q S q =
      pauliXOp (tficPgMatterIdx (q : ZMod L)) *
        pauliZProd {tficPgLinkIdx Q (q - 1), tficPgLinkIdx Q q} := by
  rw [Finset.mem_Ioo] at hq
  have hne : tficPgLinkIdx (L := L) Q (S := S) (q - 1) ≠ tficPgLinkIdx Q q := fun h ↦ by
    have := tficPgLinkIdx_injOn L Q S (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Ico.mpr ⟨by omega, hq.2⟩) h; omega
  have c1 : Commute (tficPgLinkZ (L := L) Q (S := S) (q - 1)) (tficPgMatterX (q : ZMod L)) := by
    rw [tficPgLinkZ_def, tficPgMatterX_def]
    exact pauliZ_comm_pauliX_of_ne (tficPgLinkIdx_ne_matterIdx Q (q - 1) (q : ZMod L))
  rw [tficPgGaussOp_def, c1.eq, mul_assoc,
    pauliZProd_insert_of_notMem _ _ (by rw [Finset.mem_singleton]; exact hne),
    pauliZProd_singleton, tficPgLinkZ_def, tficPgLinkZ_def, tficPgMatterX_def]
lemma tficPgGaussOp_mul_self (L Q S : ℕ) [NeZero L] [NeZero S] (q : ℕ) :
    tficPgGaussOp L Q S q * tficPgGaussOp L Q S q = 1 := by
  simp only [tficPgGaussOp_def, tficPgLinkZ_def, tficPgMatterX_def]
  have c1 : Commute (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)))
      (pauliXOp (tficPgMatterIdx (q : ZMod L))) :=
    pauliZ_comm_pauliX_of_ne (tficPgLinkIdx_ne_matterIdx Q (q - 1) (q : ZMod L))
  have c2 : Commute (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) q))
      (pauliXOp (tficPgMatterIdx (q : ZMod L))) :=
    pauliZ_comm_pauliX_of_ne (tficPgLinkIdx_ne_matterIdx Q q (q : ZMod L))
  have c3 : Commute (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)))
      (pauliZOp (tficPgLinkIdx Q q)) := pauliZOp_commute _ _
  have hreord : pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)) *
      pauliXOp (tficPgMatterIdx (q : ZMod L)) * pauliZOp (tficPgLinkIdx Q q) =
      pauliXOp (tficPgMatterIdx (q : ZMod L)) *
        (pauliZOp (tficPgLinkIdx Q (q - 1)) * pauliZOp (tficPgLinkIdx Q q)) := by
    rw [c1.eq, mul_assoc]
  have hZZ : (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)) *
        pauliZOp (tficPgLinkIdx Q q)) *
      (pauliZOp (tficPgLinkIdx Q (q - 1)) * pauliZOp (tficPgLinkIdx Q q)) = 1 := by
    rw [mul_assoc, ← mul_assoc (pauliZOp (tficPgLinkIdx Q q)), c3.symm.eq, mul_assoc,
      pauliZ_sq, mul_one, pauliZ_sq]
  have hcXZ : Commute (pauliXOp (tficPgMatterIdx (L := L) (S := S) (q : ZMod L)))
      (pauliZOp (tficPgLinkIdx Q (q - 1)) * pauliZOp (tficPgLinkIdx Q q)) :=
    c1.symm.mul_right c2.symm
  rw [hreord, mul_assoc, ← mul_assoc _ (pauliXOp _), hcXZ.symm.eq, mul_assoc (pauliXOp _), hZZ,
    mul_one, pauliX_sq]
lemma tficPgGaussOp_comm (L Q S : ℕ) [NeZero L] [NeZero S] {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Finset.Ioo Q (Q + S)) (h₂ : q₂ ∈ Finset.Ioo Q (Q + S)) :
    Commute (tficPgGaussOp L Q S q₁) (tficPgGaussOp L Q S q₂) := by
  rw [tficPgGaussOp_eq_pauliWord h₁, tficPgGaussOp_eq_pauliWord h₂, ← pauliXProd_singleton,
    ← pauliXProd_singleton]
  exact commute_disjointPauliWord (by simp)

/-- Projector $\widehat P_{G} = \prod_{Q < q < Q + S} \frac{1 + G_q}{2}$ onto $G_q = +1$. -/
noncomputable def projTficPgGauss (L Q S : ℕ) [NeZero L] [NeZero S] :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  (Finset.Ioo Q (Q + S)).noncommProd (fun q ↦ (1 / 2 : ℂ) • (1 + tficPgGaussOp L Q S q))
    (fun _ h₁ _ h₂ _ ↦ commute_half_one_add (tficPgGaussOp_comm L Q S h₁ h₂))
lemma projTficPgGauss_def (L Q S : ℕ) [NeZero L] [NeZero S] : projTficPgGauss L Q S =
    (Finset.Ioo Q (Q + S)).noncommProd (fun q ↦ (1 / 2 : ℂ) • (1 + tficPgGaussOp L Q S q))
      (fun _ h₁ _ h₂ _ ↦ commute_half_one_add (tficPgGaussOp_comm L Q S h₁ h₂)) := by rfl
/-- Gauge-reduced dimension on the partially gauged 1D chain:
$\dim(\mathrm{range}(\widehat P_G)) = 2^{(L + S) - (S - 1)} = 2^{L + 1}$. -/
theorem finrank_range_projTficPgGauss (L Q S : ℕ) [NeZero L] [NeZero S] (hS : 1 ≤ S)
    (hQ : Q + S < L) :
    Module.finrank ℂ (LinearMap.range (projTficPgGauss L Q S)) = 2 ^ (L + 1) := by
  have hcomm : (↑(Finset.Ioo Q (Q + S)) : Set ℕ).Pairwise (Function.onFun Commute fun q ↦
      (1 / 2 : ℂ) • (1 + pauliXOp (tficPgMatterIdx (L := L) (S := S) (q : ZMod L)) *
        pauliZProd {tficPgLinkIdx Q (q - 1), tficPgLinkIdx Q q})) :=
    fun _ h₁ _ h₂ _ ↦ commute_half_one_add (by
      rw [← tficPgGaussOp_eq_pauliWord h₁, ← tficPgGaussOp_eq_pauliWord h₂]
      exact tficPgGaussOp_comm L Q S h₁ h₂)
  have heq : projTficPgGauss L Q S = (Finset.Ioo Q (Q + S)).noncommProd (fun q ↦ (1 / 2 : ℂ) •
      (1 + pauliXOp (tficPgMatterIdx (q : ZMod L)) *
        pauliZProd {tficPgLinkIdx Q (q - 1), tficPgLinkIdx Q q})) hcomm := by
    rw [projTficPgGauss_def]; refine Finset.noncommProd_congr rfl (fun q hq ↦ ?_) _
    rw [tficPgGaussOp_eq_pauliWord hq]
  have hinj := (tficPgMatterIdx_injOn_Ico L Q S (Q + S) (by omega)).mono
    (Finset.coe_subset.mpr Finset.Ioo_subset_Ico_self)
  rw [heq, finrank_range_gaussProj (Finset.Ioo Q (Q + S))
    (fun q ↦ tficPgMatterIdx (q : ZMod L)) (fun q ↦ {tficPgLinkIdx Q (q - 1), tficPgLinkIdx Q q})
    hinj (fun v _ u _ h ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h
      with h | h <;> exact tficPgMatterIdx_ne_linkIdx Q _ _ h) hcomm, Nat.card_Ioo]
  congr 1; omega

/-- Gauge-invariant dressed link operator $\widehat X_{\bar q}$ (`NEW-PRL.tex` L1310–1315):
$\tilde X_{\bar q}$ dressed by matter $Z_v$ on interior endpoints $v \in \{q, q+1\} \cap (Q, Q+S)$.
-/
def tficPgHatX (L Q S : ℕ) [NeZero L] [NeZero S] (q : ℕ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  tficPgLinkX Q q * pauliZProd (({q, q + 1} ∩ Finset.Ioo Q (Q + S)).image
    (fun v : ℕ ↦ tficPgMatterIdx (v : ZMod L)))
/-- Gauge-invariant link operator $\widehat Z_{\bar q} = \tilde Z_{\bar q}$. -/
def tficPgHatZ (L Q S : ℕ) [NeZero S] (q : ℕ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S := tficPgLinkZ Q q
lemma tficPgHatX_def (L Q S : ℕ) [NeZero L] [NeZero S] (q : ℕ) : tficPgHatX L Q S q =
    tficPgLinkX Q q * pauliZProd (({q, q + 1} ∩ Finset.Ioo Q (Q + S)).image
      (fun v : ℕ ↦ tficPgMatterIdx (v : ZMod L))) := by rfl
lemma tficPgHatZ_def (L Q S : ℕ) [NeZero S] (q : ℕ) :
    tficPgHatZ L Q S q = tficPgLinkZ Q q := by rfl
lemma tficPgHatX_left {L Q S : ℕ} [NeZero L] [NeZero S] (hS : 2 ≤ S) :
    tficPgHatX L Q S Q = tficPgLinkX Q Q * tficPgMatterZ ((Q + 1 : ℕ) : ZMod L) := by
  have hinter : ({Q, Q + 1} ∩ Finset.Ioo Q (Q + S)) = {Q + 1} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  rw [tficPgHatX_def, hinter, Finset.image_singleton, pauliZProd_singleton, tficPgMatterZ_def]
lemma tficPgHatX_bulk {L Q S : ℕ} [NeZero L] [NeZero S] (hQ : Q + S < L) {q : ℕ} (hq1 : Q < q)
    (hq2 : q + 1 < Q + S) : tficPgHatX L Q S q = tficPgMatterZ (q : ZMod L) *
      tficPgLinkX Q q * tficPgMatterZ ((q + 1 : ℕ) : ZMod L) := by
  have hinter : ({q, q + 1} ∩ Finset.Ioo Q (Q + S)) = {q, q + 1} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  have hne : tficPgMatterIdx (L := L) (S := S) (q : ZMod L) ≠
      tficPgMatterIdx ((q + 1 : ℕ) : ZMod L) := fun h ↦ by
    rw [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt (by omega) (by omega)] at h; omega
  have c : Commute (tficPgLinkX (L := L) Q (S := S) q) (tficPgMatterZ (q : ZMod L)) := by
    rw [tficPgLinkX_def, tficPgMatterZ_def]
    exact pauliX_comm_pauliZ_of_ne' (tficPgLinkIdx_ne_matterIdx Q q (q : ZMod L))
  rw [tficPgHatX_def, hinter, Finset.image_insert, Finset.image_singleton,
    pauliZProd_insert_of_notMem _ _ (by rw [Finset.mem_singleton]; exact hne),
    pauliZProd_singleton, ← tficPgMatterZ_def, ← tficPgMatterZ_def, ← mul_assoc, c.eq]
lemma tficPgHatX_right {L Q S : ℕ} [NeZero L] [NeZero S] (hS : 2 ≤ S) :
    tficPgHatX L Q S (Q + S - 1) =
      tficPgMatterZ ((Q + S - 1 : ℕ) : ZMod L) * tficPgLinkX Q (Q + S - 1) := by
  have hinter : ({Q + S - 1, Q + S - 1 + 1} ∩ Finset.Ioo Q (Q + S)) = {Q + S - 1} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  have c : Commute (tficPgLinkX (L := L) Q (S := S) (Q + S - 1))
      (tficPgMatterZ ((Q + S - 1 : ℕ) : ZMod L)) := by
    rw [tficPgLinkX_def, tficPgMatterZ_def]
    exact pauliX_comm_pauliZ_of_ne' (tficPgLinkIdx_ne_matterIdx Q _ _)
  rw [tficPgHatX_def, hinter, Finset.image_singleton, pauliZProd_singleton, ← tficPgMatterZ_def,
    c.eq]

private lemma link_singleton_inter_gauss {L Q S : ℕ} [NeZero S] {q r : ℕ}
    (hq : q ∈ Finset.Ico Q (Q + S)) (hr : r ∈ Finset.Ioo Q (Q + S)) :
    ({tficPgLinkIdx (L := L) Q (S := S) q} : Finset _) ∩
        {tficPgLinkIdx Q (r - 1), tficPgLinkIdx Q r} =
      if r = q ∨ r = q + 1 then {tficPgLinkIdx Q q} else ∅ := by
  rw [Finset.mem_Ico] at hq; rw [Finset.mem_Ioo] at hr
  split_ifs with h <;> ext k
  · simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert, and_iff_left_iff_imp]
    rintro rfl; rcases h with rfl | rfl
    · right; rfl
    · left; simp
  · simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl (he | he)
    · have := tficPgLinkIdx_injOn L Q S (Finset.mem_Ico.mpr hq)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) he; omega
    · have := tficPgLinkIdx_injOn L Q S (Finset.mem_Ico.mpr hq)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) he; omega

lemma tficPgHatX_comm_gaussOp {L Q S : ℕ} [NeZero L] [NeZero S] (hQ : Q + S < L) {q r : ℕ}
    (hq : q ∈ Finset.Ico Q (Q + S)) (hr : r ∈ Finset.Ioo Q (Q + S)) :
    Commute (tficPgHatX L Q S q) (tficPgGaussOp L Q S r) := by
  have hr' := Finset.mem_Ioo.mp hr
  rw [tficPgHatX_def, tficPgLinkX_def, ← pauliXProd_singleton, tficPgGaussOp_eq_pauliWord hr,
    ← pauliXProd_singleton]
  refine commute_disjointPauliWord ?_
  have h2 := singleton_inter_image_of_injOn (a := r)
    (s := Finset.Ioo Q (Q + S)) (t := {q, q + 1} ∩ Finset.Ioo Q (Q + S)) hr
    Finset.inter_subset_right ((tficPgMatterIdx_injOn_Ico L Q S (Q + S) (by omega)).mono (by
      intro v hv; simp only [Finset.mem_coe, Finset.mem_Ioo, Finset.mem_Ico] at hv ⊢; omega))
  have hmem : (r ∈ {q, q + 1} ∩ Finset.Ioo Q (Q + S)) ↔ (r = q ∨ r = q + 1) := by
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, hr, and_true]
  rw [link_singleton_inter_gauss hq hr, h2, if_congr hmem rfl rfl]; split_ifs <;> simp
lemma tficPgHatZ_comm_gaussOp (L Q S : ℕ) [NeZero L] [NeZero S] {q r : ℕ} :
    Commute (tficPgHatZ L Q S q) (tficPgGaussOp L Q S r) := by
  rw [tficPgHatZ_def, tficPgGaussOp_def, tficPgLinkZ_def, tficPgLinkZ_def, tficPgMatterX_def]
  exact ((pauliZOp_commute _ _).mul_right
    (pauliZ_comm_pauliX_of_ne (tficPgLinkIdx_ne_matterIdx Q q _))).mul_right
      (pauliZOp_commute _ _)
lemma tficPgHatX_mul_self (L Q S q : ℕ) [NeZero L] [NeZero S] :
    tficPgHatX L Q S q * tficPgHatX L Q S q = 1 := by
  rw [tficPgHatX_def, tficPgLinkX_def, ← pauliXProd_singleton]
  exact pauliWord_mul_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr
    (singleton_inter_image_empty fun _ _ ↦ tficPgMatterIdx_ne_linkIdx _ _ _))
lemma tficPgHatZ_mul_self (L Q S q : ℕ) [NeZero S] :
    tficPgHatZ L Q S q * tficPgHatZ L Q S q = 1 := by
  rw [tficPgHatZ_def, tficPgLinkZ_def, pauliZ_sq]
lemma tficPgHatX_comm (L Q S q₁ q₂ : ℕ) [NeZero L] [NeZero S] :
    Commute (tficPgHatX L Q S q₁) (tficPgHatX L Q S q₂) := by
  rw [tficPgHatX_def, tficPgHatX_def, tficPgLinkX_def, tficPgLinkX_def, ← pauliXProd_singleton,
    ← pauliXProd_singleton]
  exact commute_disjointPauliWord (by
    rw [singleton_inter_image_empty fun _ _ ↦ tficPgMatterIdx_ne_linkIdx _ _ _,
      singleton_inter_image_empty fun _ _ ↦ tficPgMatterIdx_ne_linkIdx _ _ _])
lemma tficPgHatZ_comm (L Q S q₁ q₂ : ℕ) [NeZero S] :
    Commute (tficPgHatZ L Q S q₁) (tficPgHatZ L Q S q₂) := by
  rw [tficPgHatZ_def, tficPgHatZ_def, tficPgLinkZ_def, tficPgLinkZ_def]; exact pauliZOp_commute _ _
lemma tficPgHatX_mul_tficPgHatZ_same (L Q S q : ℕ) [NeZero L] [NeZero S] :
    tficPgHatX L Q S q * tficPgHatZ L Q S q = -(tficPgHatZ L Q S q * tficPgHatX L Q S q) := by
  rw [tficPgHatX_def, tficPgHatZ_def, tficPgLinkX_def, tficPgLinkZ_def, ← pauliXProd_singleton]
  exact pauliXSingleton_mul_pauliZProd_anticomm _ _
lemma tficPgHatX_comm_tficPgHatZ_of_ne {L Q S : ℕ} [NeZero L] [NeZero S] {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Finset.Ico Q (Q + S)) (h₂ : q₂ ∈ Finset.Ico Q (Q + S)) (hne : q₁ ≠ q₂) :
    Commute (tficPgHatX L Q S q₁) (tficPgHatZ L Q S q₂) := by
  rw [tficPgHatX_def, tficPgHatZ_def, tficPgLinkX_def, tficPgLinkZ_def, ← pauliXProd_singleton,
    ← pauliZProd_singleton, ← one_mul (pauliZProd {tficPgLinkIdx Q q₂}), ← pauliXProd_empty]
  refine commute_disjointPauliWord ?_
  have h12 : ({tficPgLinkIdx (L := L) Q (S := S) q₁} : Finset _) ∩ {tficPgLinkIdx Q q₂} = ∅ := by
    ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, he⟩; exact hne (tficPgLinkIdx_injOn L Q S h₁ h₂ he)
  rw [h12, Finset.empty_inter]

/-- Partially gauged finite-chain Hamiltonian $\tilde H_{\mathrm{TFIC}}$ on `tficPgSpace L S`. -/
noncomputable def tficPgHam (L Q S : ℕ) [NeZero L] [NeZero S] (g : ℝ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  - ((∑ q ∈ Finset.Ico Q (Q + S), (g⁻¹ : ℂ) •
      (tficPgMatterZ (q : ZMod L) * tficPgLinkX Q q * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
    (∑ q ∈ Finset.range L \ Finset.Ico Q (Q + S),
      (g⁻¹ : ℂ) • (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
    (∑ q ∈ Finset.range L, (g : ℂ) • tficPgMatterX (q : ZMod L)))
lemma tficPgHam_def (L Q S : ℕ) [NeZero L] [NeZero S] (g : ℝ) : tficPgHam L Q S g =
    - ((∑ q ∈ Finset.Ico Q (Q + S), (g⁻¹ : ℂ) •
        (tficPgMatterZ (q : ZMod L) * tficPgLinkX Q q * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
      (∑ q ∈ Finset.range L \ Finset.Ico Q (Q + S),
        (g⁻¹ : ℂ) • (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
      (∑ q ∈ Finset.range L, (g : ℂ) • tficPgMatterX (q : ZMod L))) := by rfl
/-- Dual bulk TFIC Hamiltonian $H_{\mathrm{TFI}}(g^{-1}, Q < q < Q + S)$ in dressed operators
$\widehat X_{\bar q}, \widehat Z_{\bar q}$ (`NEW-PRL.tex` L1314). -/
noncomputable def tficPgDualBulkHam (L Q S : ℕ) [NeZero L] [NeZero S] (k : ℝ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  - ((∑ q ∈ Finset.Ioo Q (Q + S), (k⁻¹ : ℂ) • (tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q)) +
    (∑ q ∈ Finset.Ioo Q (Q + S - 1), (k : ℂ) • tficPgHatX L Q S q))
lemma tficPgDualBulkHam_def (L Q S : ℕ) [NeZero L] [NeZero S] (k : ℝ) :
    tficPgDualBulkHam L Q S k = - ((∑ q ∈ Finset.Ioo Q (Q + S),
        (k⁻¹ : ℂ) • (tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q)) +
      (∑ q ∈ Finset.Ioo Q (Q + S - 1), (k : ℂ) • tficPgHatX L Q S q)) := by rfl
/-- Projected partial-gauged defect Hamiltonian (`NEW-PRL.tex` L1314–1315) on `tficPgSpace L S`. -/
noncomputable def tficPgProjHam (L Q S : ℕ) [NeZero L] [NeZero S] (g : ℝ) :
    tficPgSpace L S →ₗ[ℂ] tficPgSpace L S :=
  - (∑ q ∈ Finset.Ico 0 Q, ((g⁻¹ : ℂ) •
        (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L)) +
      (g : ℂ) • tficPgMatterX (q : ZMod L))) +
    tficPgDualBulkHam L Q S g⁻¹ -
    ((g⁻¹ : ℂ) • (tficPgHatX L Q S Q * tficPgMatterZ (Q : ZMod L)) +
      (g : ℂ) • tficPgMatterX (Q : ZMod L)) -
    ((g⁻¹ : ℂ) • (tficPgHatX L Q S (Q + S - 1) * tficPgMatterZ ((Q + S : ℕ) : ZMod L)) +
      (g : ℂ) • tficPgMatterX ((Q + S : ℕ) : ZMod L)) -
    ((∑ q ∈ Finset.Ico (Q + S) L, (g⁻¹ : ℂ) •
        (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
      (∑ q ∈ Finset.Ioo (Q + S) L, (g : ℂ) • tficPgMatterX (q : ZMod L)))
lemma tficPgProjHam_def (L Q S : ℕ) [NeZero L] [NeZero S] (g : ℝ) : tficPgProjHam L Q S g =
    - (∑ q ∈ Finset.Ico 0 Q, ((g⁻¹ : ℂ) •
          (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L)) +
        (g : ℂ) • tficPgMatterX (q : ZMod L))) +
      tficPgDualBulkHam L Q S g⁻¹ -
      ((g⁻¹ : ℂ) • (tficPgHatX L Q S Q * tficPgMatterZ (Q : ZMod L)) +
        (g : ℂ) • tficPgMatterX (Q : ZMod L)) -
      ((g⁻¹ : ℂ) • (tficPgHatX L Q S (Q + S - 1) * tficPgMatterZ ((Q + S : ℕ) : ZMod L)) +
        (g : ℂ) • tficPgMatterX ((Q + S : ℕ) : ZMod L)) -
      ((∑ q ∈ Finset.Ico (Q + S) L, (g⁻¹ : ℂ) •
          (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L))) +
        (∑ q ∈ Finset.Ioo (Q + S) L, (g : ℂ) • tficPgMatterX (q : ZMod L))) := by rfl

theorem tficPgGaussOp_comm_tficPgHam {L Q S : ℕ} [NeZero L] [NeZero S] (hQ : Q + S < L)
    {r : ℕ} (hr : r ∈ Finset.Ioo Q (Q + S)) (g : ℝ) :
    Commute (tficPgGaussOp L Q S r) (tficPgHam L Q S g) := by
  have hr' := Finset.mem_Ioo.mp hr
  rw [tficPgHam_def]; refine Commute.neg_right (Commute.add_right (Commute.add_right
    (Commute.sum_right _ _ _ fun q hq ↦ Commute.smul_right ?_ _)
    (Commute.sum_right _ _ _ fun q hq ↦ Commute.smul_right ?_ _))
    (Commute.sum_right _ _ _ fun q _ ↦ Commute.smul_right ?_ _))
  · have hq' := Finset.mem_Ico.mp hq
    rw [tficPgGaussOp_eq_pauliWord hr, ← pauliXProd_singleton]
    have hq_eq : tficPgMatterZ (L := L) (S := S) (q : ZMod L) * tficPgLinkX Q q *
        tficPgMatterZ ((q + 1 : ℕ) : ZMod L) = pauliXProd {tficPgLinkIdx Q q} *
          pauliZProd {tficPgMatterIdx (q : ZMod L), tficPgMatterIdx ((q + 1 : ℕ) : ZMod L)} := by
      have c : Commute (tficPgMatterZ (L := L) (S := S) (q : ZMod L)) (tficPgLinkX Q q) := by
        rw [tficPgMatterZ_def, tficPgLinkX_def]
        exact pauliZ_comm_pauliX_of_ne (tficPgMatterIdx_ne_linkIdx Q _ _)
      have hne : tficPgMatterIdx (L := L) (S := S) (q : ZMod L) ≠
          tficPgMatterIdx ((q + 1 : ℕ) : ZMod L) := fun h ↦ by
        rw [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt (by omega) (by omega)] at h; omega
      rw [c.eq, mul_assoc,
        pauliZProd_insert_of_notMem _ _ (by rw [Finset.mem_singleton]; exact hne),
        pauliZProd_singleton, tficPgLinkX_def, tficPgMatterZ_def, tficPgMatterZ_def,
        pauliXProd_singleton]
    rw [hq_eq]; refine commute_disjointPauliWord ?_
    have h1 := singleton_inter_image_of_injOn (a := r)
      (s := Finset.Ico Q (Q + S + 1)) (t := {q, q + 1})
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (Finset.coe_subset.mpr fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_Ico]; omega)
      (tficPgMatterIdx_injOn_Ico L Q S (Q + S + 1) (by omega))
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton] at h1
    rw [h1, link_singleton_inter_gauss hq hr]; split_ifs <;> simp
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hq
    rw [tficPgGaussOp_eq_pauliWord hr, ← pauliXProd_singleton,
      ← one_mul (tficPgMatterZ (q : ZMod L) * tficPgMatterZ ((q + 1 : ℕ) : ZMod L)),
      ← pauliXProd_empty]
    have hne1 : tficPgMatterIdx (L := L) (S := S) (r : ZMod L) ≠ tficPgMatterIdx (q : ZMod L) :=
      fun h ↦ by rw [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt (by omega) hq.1] at h; omega
    have hne2 : tficPgMatterIdx (L := L) (S := S) (r : ZMod L) ≠
        tficPgMatterIdx ((q + 1 : ℕ) : ZMod L) := fun h ↦ by
      by_cases hqL : q + 1 = L
      · rw [hqL, ZMod.natCast_self, ← Nat.cast_zero, tficPgMatterIdx_inj,
          zmod_natCast_eq_iff_lt (by omega) (by omega)] at h; omega
      · rw [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt (by omega) (by omega)] at h; omega
    have hrq : tficPgMatterZ (L := L) (S := S) (q : ZMod L) *
        tficPgMatterZ ((q + 1 : ℕ) : ZMod L) =
        pauliZProd {tficPgMatterIdx (q : ZMod L), tficPgMatterIdx ((q + 1 : ℕ) : ZMod L)} := by
      have hne : tficPgMatterIdx (L := L) (S := S) (q : ZMod L) ≠
          tficPgMatterIdx ((q + 1 : ℕ) : ZMod L) := fun h ↦ by
        by_cases hqL : q + 1 = L
        · rw [hqL, ZMod.natCast_self, ← Nat.cast_zero, tficPgMatterIdx_inj,
            zmod_natCast_eq_iff_lt hq.1 (by omega)] at h; omega
        · rw [tficPgMatterIdx_inj, zmod_natCast_eq_iff_lt hq.1 (by omega)] at h; omega
      rw [pauliZProd_insert_of_notMem _ _ (by rw [Finset.mem_singleton]; exact hne),
        pauliZProd_singleton, tficPgMatterZ_def, tficPgMatterZ_def]
    rw [hrq]; refine commute_disjointPauliWord ?_
    have hinter : ({tficPgMatterIdx (L := L) (S := S) (r : ZMod L)} : Finset _) ∩
        {tficPgMatterIdx (q : ZMod L), tficPgMatterIdx ((q + 1 : ℕ) : ZMod L)} = ∅ := by
      ext k; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl (h | h)
      · exact hne1 h
      · exact hne2 h
    rw [hinter, Finset.empty_inter, Finset.card_empty]
  · rw [tficPgGaussOp_eq_pauliWord hr, tficPgMatterX_def, ← pauliXProd_singleton,
      ← mul_one (pauliXOp (tficPgMatterIdx (q : ZMod L))), ← pauliXProd_singleton,
      ← pauliZProd_empty]
    exact commute_disjointPauliWord (by simp)

theorem tficPgHam_mul_projTficPgGauss {L Q S : ℕ} [NeZero L] [NeZero S] (hS : 2 ≤ S)
    (hQ : Q + S < L) (g : ℝ) :
    tficPgHam L Q S g * projTficPgGauss L Q S = tficPgProjHam L Q S g * projTficPgGauss L Q S := by
  have hG : ∀ q ∈ Finset.Ioo Q (Q + S), tficPgMatterX (L := L) (S := S) (q : ZMod L) *
      projTficPgGauss L Q S = (tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q) *
        projTficPgGauss L Q S := fun q hq ↦ by
    have hmul : tficPgGaussOp L Q S q * projTficPgGauss L Q S = projTficPgGauss L Q S :=
      mul_noncommProd_half_one_add (Finset.Ioo Q (Q + S)) (tficPgGaussOp L Q S)
        (tficPgGaussOp_mul_self L Q S) _ hq
    have hZZ : (tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q) *
        tficPgGaussOp L Q S q = tficPgMatterX (q : ZMod L) := by
      rw [tficPgHatZ_def, tficPgHatZ_def, tficPgGaussOp_def, tficPgLinkZ_def, tficPgLinkZ_def,
        tficPgMatterX_def]
      have c1 : Commute (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)))
          (pauliZOp (tficPgLinkIdx Q q)) := pauliZOp_commute _ _
      have c2 : Commute (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) q))
          (pauliXOp (tficPgMatterIdx (q : ZMod L))) :=
        pauliZ_comm_pauliX_of_ne (tficPgLinkIdx_ne_matterIdx Q q _)
      have hreord : pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)) *
          pauliXOp (tficPgMatterIdx (q : ZMod L)) * pauliZOp (tficPgLinkIdx Q q) =
          (pauliZOp (tficPgLinkIdx Q (q - 1)) * pauliZOp (tficPgLinkIdx Q q)) *
            pauliXOp (tficPgMatterIdx (q : ZMod L)) := by
        rw [mul_assoc, c2.symm.eq, ← mul_assoc]
      have hsq : (pauliZOp (tficPgLinkIdx (L := L) Q (S := S) (q - 1)) *
            pauliZOp (tficPgLinkIdx Q q)) *
          (pauliZOp (tficPgLinkIdx Q (q - 1)) * pauliZOp (tficPgLinkIdx Q q)) = 1 := by
        rw [mul_assoc, ← mul_assoc (pauliZOp (tficPgLinkIdx Q q)), c1.symm.eq, mul_assoc,
          pauliZ_sq, mul_one, pauliZ_sq]
      rw [hreord, ← mul_assoc, hsq, one_mul]
    have hact := congr_arg ((tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q) * ·) hmul
    rwa [← mul_assoc, hZZ] at hact
  have hLbond : tficPgMatterZ (L := L) (S := S) (Q : ZMod L) * tficPgLinkX Q Q *
      tficPgMatterZ ((Q + 1 : ℕ) : ZMod L) = tficPgHatX L Q S Q * tficPgMatterZ (Q : ZMod L) := by
    have c1 : Commute (tficPgMatterZ (L := L) (S := S) (Q : ZMod L)) (tficPgLinkX Q Q) := by
      rw [tficPgMatterZ_def, tficPgLinkX_def]
      exact pauliZ_comm_pauliX_of_ne (tficPgMatterIdx_ne_linkIdx Q _ _)
    have c2 : Commute (tficPgMatterZ (L := L) (S := S) (Q : ZMod L))
        (tficPgMatterZ ((Q + 1 : ℕ) : ZMod L)) := by
      rw [tficPgMatterZ_def, tficPgMatterZ_def]; exact pauliZOp_commute _ _
    rw [tficPgHatX_left hS, c1.eq, mul_assoc, c2.eq, ← mul_assoc]
  have hRbond : tficPgMatterZ (L := L) (S := S) ((Q + S - 1 : ℕ) : ZMod L) *
      tficPgLinkX Q (Q + S - 1) * tficPgMatterZ ((Q + S - 1 + 1 : ℕ) : ZMod L) =
      tficPgHatX L Q S (Q + S - 1) * tficPgMatterZ ((Q + S : ℕ) : ZMod L) := by
    rw [tficPgHatX_right hS, show Q + S - 1 + 1 = Q + S by omega]
  have hIco_gauged : Finset.Ico Q (Q + S) =
      insert Q (insert (Q + S - 1) (Finset.Ioo Q (Q + S - 1))) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hDiff : Finset.range L \ Finset.Ico Q (Q + S) = Finset.Ico 0 Q ∪ Finset.Ico (Q + S) L := by
    ext q; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
  have hRange :
      Finset.range L = (Finset.Ico 0 Q ∪ Finset.Ico (Q + S) L) ∪ Finset.Ico Q (Q + S) := by
    ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hIco_top : Finset.Ico (Q + S) L = insert (Q + S) (Finset.Ioo (Q + S) L) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hIco_mid : Finset.Ico Q (Q + S) = insert Q (Finset.Ioo Q (Q + S)) := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [tficPgHam_def, tficPgProjHam_def, tficPgDualBulkHam_def]
  simp only [neg_add, sub_eq_add_neg, add_mul, Finset.sum_mul, smul_mul_assoc, Complex.ofReal_inv,
    inv_inv, neg_mul]
  rw [hDiff, Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega),
    hIco_gauged, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hLbond, hRbond]
  have hbulk : ∑ q ∈ Finset.Ioo Q (Q + S - 1), (g⁻¹ : ℂ) • (tficPgMatterZ (L := L) (S := S)
      (q : ZMod L) * tficPgLinkX Q q * tficPgMatterZ ((q + 1 : ℕ) : ZMod L) *
        projTficPgGauss L Q S) = ∑ q ∈ Finset.Ioo Q (Q + S - 1),
      (g⁻¹ : ℂ) • (tficPgHatX L Q S q * projTficPgGauss L Q S) :=
    Finset.sum_congr rfl fun q hq ↦ by
      rw [Finset.mem_Ioo] at hq; rw [(tficPgHatX_bulk hQ hq.1 (by omega)).symm]
  have hRange' : ∑ q ∈ Finset.range L, (g : ℂ) •
      (tficPgMatterX (L := L) (S := S) (q : ZMod L) * projTficPgGauss L Q S) =
      (∑ q ∈ Finset.Ico 0 Q, (g : ℂ) • (tficPgMatterX (q : ZMod L) * projTficPgGauss L Q S)) +
      ((g : ℂ) • (tficPgMatterX ((Q + S : ℕ) : ZMod L) * projTficPgGauss L Q S) +
        ∑ q ∈ Finset.Ioo (Q + S) L, (g : ℂ) • (tficPgMatterX (q : ZMod L) *
          projTficPgGauss L Q S)) +
      ((g : ℂ) • (tficPgMatterX (Q : ZMod L) * projTficPgGauss L Q S) +
        ∑ q ∈ Finset.Ioo Q (Q + S), (g : ℂ) • (tficPgHatZ L Q S (q - 1) * tficPgHatZ L Q S q *
          projTficPgGauss L Q S)) := by
    rw [hRange, Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        simp only [Finset.mem_Ico] at h1 h2; omega),
      hIco_top, Finset.sum_insert (by simp), hIco_mid, Finset.sum_insert (by simp)]
    congr 1; congr 1; exact Finset.sum_congr rfl fun q hq ↦ by rw [hG q hq]
  rw [hbulk, hRange']; simp only [Finset.sum_add_distrib]; abel

end PartialGaugingTFIC

end Papers.arxiv_2512_21436
