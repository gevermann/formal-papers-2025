module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.HilbertCochains

/-!
# Simplicial Coboundary, Formal Adjoint `δ^k`, and Nilpotency

Formalizes Section 3.2.2 (`rem:dsq-zero`, `lem:2-3-1`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`): the skew and unsigned symmetric coboundaries, the nilpotency `d^{k+1} d^k = 0`
and its `K_3` counterexample in the symmetric convention, the formal adjoint `codifferential`
`δ^k`, Green's identity on compactly supported skew cochains, `δ^k δ^{k+1} = 0`, and the
`triangleFlagComplex` intended-domain witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `skewIndicator`, `tsum_skewIndicator_mul`.
* `coboundary`, `isSkewCochain_coboundary`, `coboundary_comp_coboundary`.
* `symCoboundary`, `symCoboundary_comp_symCoboundary_ne_zero_witness`.
* `codifferential`, `isSkewCochain_codifferential`, `finite_support_codifferential`,
  `tsum_inner_coboundary_eq_codifferential`, `codifferential_unique`,
  `codifferential_comp_codifferential`.
* `triangleFlagComplex`, `triangleFlagComplex_nontrivial_operators`.

## Source correspondence

* `rem:dsq-zero` — `coboundary_comp_coboundary`,
  `symCoboundary_comp_symCoboundary_ne_zero_witness`, `codifferential_comp_codifferential`.
* `lem:2-3-1` — `codifferential`, `tsum_inner_coboundary_eq_codifferential`,
  `codifferential_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

/-! ### 6. Simplicial coboundaries, Remark 3.7, and formal adjoints (Lemma 3.8) -/

noncomputable section CoboundaryAndCodifferential

variable {V : Type*} {n : ℕ}

/-- Skew indicator cochain of an ordered `k`-clique `x₀`. -/
def skewIndicator (G : SimpleGraph V) (k : ℕ) (x₀ y : OrderedClique G k) : ℂ := by
  classical exact ∑ π : Equiv.Perm (Fin (k + 1)),
    if y = x₀.permute π then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0

@[simp] theorem skewIndicator_self {G : SimpleGraph V} {k : ℕ} (x₀ : OrderedClique G k) :
    skewIndicator G k x₀ x₀ = 1 := by
  classical
  have hiff : ∀ π : Equiv.Perm (Fin (k + 1)), x₀ = x₀.permute π ↔ π = 1 := fun π ↦ by
    rw [eq_comm, ← x₀.permute_eq_iff, x₀.permute_one]
  simp [skewIndicator, hiff]

theorem isSkewCochain_skewIndicator {G : SimpleGraph V} {k : ℕ} (x₀ : OrderedClique G k) :
    IsSkewCochain G k (skewIndicator G k x₀) := by
  classical
  intro y σ; simp only [skewIndicator, Finset.mul_sum]
  let mulR : Equiv.Perm (Fin (k + 1)) ≃ Equiv.Perm (Fin (k + 1)) :=
    ⟨fun π ↦ π * σ, fun π ↦ π * σ⁻¹, fun π ↦ by simp, fun π ↦ by simp⟩
  rw [← Equiv.sum_comp mulR]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hiff : y.permute σ = x₀.permute (π * σ) ↔ y = x₀.permute π :=
    ⟨fun h ↦ by
      have h' := congr_arg (·.permute σ.symm) h
      rwa [y.permute_symm, x₀.permute_mul, OrderedClique.permute_symm] at h',
     fun h ↦ by rw [h, x₀.permute_mul]⟩
  change (if y.permute σ = x₀.permute (π * σ) then ((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) else 0) = _
  simp only [hiff, map_mul, Units.val_mul, Int.cast_mul]; split_ifs <;> ring

theorem finite_support_skewIndicator {G : SimpleGraph V} {k : ℕ} (x₀ : OrderedClique G k) :
    (Function.support (skewIndicator G k x₀)).Finite := by
  classical
  refine (Finset.univ.image (fun π : Equiv.Perm (Fin (k + 1)) ↦ x₀.permute π)).finite_toSet.subset
    fun y hy ↦ ?_
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  by_contra hall; push Not at hall
  exact hy (Finset.sum_eq_zero fun π _ ↦ by simp [(hall π).symm])

theorem tsum_skewIndicator_mul {S : WeightedFlagComplex V n} {k : ℕ}
    (x₀ : OrderedClique S.graph.toSimpleGraph k)
    {h : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hh : IsSkewCochain S.graph.toSimpleGraph k h) :
    (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' y : OrderedClique S.graph.toSimpleGraph k,
        (S.weightOnClique y : ℂ) * star (skewIndicator S.graph.toSimpleGraph k x₀ y) * h y =
      (S.weightOnClique x₀ : ℂ) * h x₀ := by
  classical
  let emb : Equiv.Perm (Fin (k + 1)) ↪ OrderedClique S.graph.toSimpleGraph k :=
    ⟨x₀.permute, x₀.permute_injective⟩
  rw [tsum_eq_sum (s := Finset.univ.map emb) fun y hy ↦ by
    have hall : ∀ π, y ≠ x₀.permute π := fun π hπ ↦
      hy (Finset.mem_map.mpr ⟨π, Finset.mem_univ _, hπ.symm⟩)
    have h0 : skewIndicator S.graph.toSimpleGraph k x₀ y = 0 :=
      Finset.sum_eq_zero fun π _ ↦ by simp [hall π]
    simp [h0], Finset.sum_map]
  have hterm : ∀ π : Equiv.Perm (Fin (k + 1)),
      (S.weightOnClique (emb π) : ℂ) *
        star (skewIndicator S.graph.toSimpleGraph k x₀ (emb π)) * h (emb π) =
        (S.weightOnClique x₀ : ℂ) * h x₀ := fun π ↦ by
    have hsi : skewIndicator S.graph.toSimpleGraph k x₀ (x₀.permute π) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) := by simp [skewIndicator, x₀.permute_eq_iff]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ <;> simp [hπ]
    change (S.weightOnClique (x₀.permute π) : ℂ) *
      star (skewIndicator S.graph.toSimpleGraph k x₀ (x₀.permute π)) * h (x₀.permute π) = _
    rw [S.weightOnClique_permute, hsi, hh x₀ π, Complex.star_def, ← Complex.ofReal_intCast,
      Complex.conj_ofReal, Complex.ofReal_intCast]
    linear_combination ((S.weightOnClique x₀ : ℂ) * h x₀) * hsq
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne',
    Complex.ofReal_one, one_mul]

/-- Simplicial coboundary `d^k` mapping `k`-cochains to `(k + 1)`-cochains. -/
def coboundary (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ)
    (x : OrderedClique G (k + 1)) : ℂ := ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * f (x.face i)
theorem coboundary_def (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ)
    (x : OrderedClique G (k + 1)) :
    coboundary G k f x = ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * f (x.face i) := rfl

private theorem face_permute_swap_castSucc_succ {G : SimpleGraph V} {k : ℕ}
    (x : OrderedClique G (k + 1)) (j : Fin (k + 1)) :
    (x.permute (Equiv.swap j.castSucc j.succ)).face j.succ = x.face j.castSucc := by
  have hj : j.castSucc < j.succ := Fin.lt_def.mpr (Nat.lt_succ_self j)
  ext a; simp only [OrderedClique.face_apply, OrderedClique.permute_apply]; apply congr_arg x.1
  rcases lt_trichotomy a j with hlt | rfl | hgt
  · have hlt₁ := Fin.castSucc_lt_castSucc_iff.mpr hlt; have hlt₂ := lt_trans hlt₁ hj
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt₂, Fin.succAbove_of_castSucc_lt _ _ hlt₁,
      Equiv.swap_apply_of_ne_of_ne hlt₁.ne hlt₂.ne]
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj, Equiv.swap_apply_left,
      Fin.succAbove_of_le_castSucc _ _ le_rfl]
  · have hle₁ := Fin.succ_le_castSucc_iff.mpr hgt; have hle₂ := le_trans hj.le hle₁
    have ha : a.castSucc < a.succ := Fin.lt_def.mpr (Nat.lt_succ_self a)
    rw [Fin.succAbove_of_le_castSucc _ _ hle₁, Fin.succAbove_of_le_castSucc _ _ hle₂,
      Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt hle₂ ha).ne' (Fin.succ_lt_succ_iff.mpr hgt).ne']

/-- `coboundary` maps skew-symmetric `k`-cochains to skew-symmetric `(k + 1)`-cochains. -/
theorem isSkewCochain_coboundary {G : SimpleGraph V} {k : ℕ}
    {f : OrderedClique G k → ℂ} (hf : IsSkewCochain G k f) :
    IsSkewCochain G (k + 1) (coboundary G k f) := by
  suffices hall : ∀ π ∈ (⊤ : Submonoid (Equiv.Perm (Fin (k + 2)))), ∀ x : OrderedClique G (k + 1),
      coboundary G k f (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * coboundary G k f x from
    fun x π ↦ hall π (Submonoid.mem_top π) x
  rw [← Equiv.Perm.mclosure_swap_castSucc_succ (k + 1)]
  refine fun π hπ ↦ Submonoid.closure_induction ?_ (fun x ↦ by simp)
    (fun _ _ _ _ ih₁ ih₂ x ↦ by
      rw [x.permute_mul, ih₂, ih₁, map_mul, Units.val_mul, Int.cast_mul]; ring) hπ
  rintro _ ⟨j, rfl⟩ x
  let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap j.castSucc j.succ
  have hj_ne : j.castSucc ≠ j.succ := Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self j))
  rw [show ((Equiv.Perm.sign σ : ℤ) : ℂ) = -1 by rw [Equiv.Perm.sign_swap hj_ne]; simp]
  simp only [coboundary_def, neg_one_mul, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp σ (fun i ↦ ((-1 : ℂ) ^ (i : ℕ)) * f ((x.permute σ).face i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi₁ : i = j.castSucc
  · subst hi₁
    rw [show σ j.castSucc = j.succ from Equiv.swap_apply_left _ _,
      face_permute_swap_castSucc_succ, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
  · by_cases hi₂ : i = j.succ
    · subst hi₂
      have hface : (x.permute σ).face j.castSucc = x.face j.succ := by
        simpa [σ, OrderedClique.permute_permute, Equiv.swap_mul_self] using
          (face_permute_swap_castSucc_succ (x.permute σ) j).symm
      rw [show σ j.succ = j.castSucc from Equiv.swap_apply_right _ _,
        hface, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hi₁)
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (Ne.symm hi₂)
      have huv : u ≠ v := fun h ↦ hj_ne (hu ▸ hv ▸ congr_arg i.succAbove h)
      have hface : (x.permute σ).face i = (x.face i).permute (Equiv.swap u v) := by
        ext a; simp only [OrderedClique.face_apply, OrderedClique.permute_apply]
        by_cases hau : a = u
        · subst hau; simp [σ, hu, hv]
        · by_cases hav : a = v
          · subst hav; simp [σ, hu, hv]
          · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ hau (Fin.succAbove_right_injective (h.trans hu.symm)))
              (fun h ↦ hav (Fin.succAbove_right_injective (h.trans hv.symm)))]
      rw [Equiv.swap_apply_of_ne_of_ne hi₁ hi₂, hface, hf (x.face i) (Equiv.swap u v),
        Equiv.Perm.sign_swap huv]; simp

/-- **Remark 3.7(i)** (`rem:dsq-zero`): `d^{k+1} ∘ d^k = 0` holds pointwise unconditionally. -/
@[simp] theorem coboundary_comp_coboundary (G : SimpleGraph V) (k : ℕ)
    (f : OrderedClique G k → ℂ) : coboundary G (k + 1) (coboundary G k f) = 0 := by
  ext x; simp only [Pi.zero_apply, coboundary_def, Finset.mul_sum, ← Finset.sum_product']
  let inv : Equiv.Perm (Fin (k + 3) × Fin (k + 2)) :=
    ⟨fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1),
     fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1),
     fun ⟨i, j⟩ ↦
       Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j),
     fun ⟨i, j⟩ ↦
       Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)⟩
  let term : Fin (k + 3) × Fin (k + 2) → ℂ := fun p ↦
    (-1 : ℂ) ^ (p.1 : ℕ) * ((-1 : ℂ) ^ (p.2 : ℕ) * f ((x.face p.1).face p.2))
  change ∑ p ∈ Finset.univ ×ˢ Finset.univ, term p = 0; rw [Finset.univ_product_univ]
  have hneg : ∀ p : Fin (k + 3) × Fin (k + 2), term (inv p) = -term p := fun ⟨i, j⟩ ↦ by
    have hface : (x.face (i.succAbove j)).face (j.predAbove i) = (x.face i).face j := by
      ext a; exact congr_arg x.1 (Fin.succAbove_succAbove_succAbove_predAbove i j a)
    have hsign : (-1 : ℂ) ^ ((i.succAbove j : Fin (k + 3)) : ℕ) *
        (-1 : ℂ) ^ ((j.predAbove i : Fin (k + 2)) : ℕ) =
        -((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) := by
      rw [← pow_add, ← pow_add]
      rcases lt_or_ge j.castSucc i with hlt | hle
      · have := Fin.lt_def.mp hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc,
          Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.val_pred,
          show (i : ℕ) + (j : ℕ) = ((j : ℕ) + ((i : ℕ) - 1)) + 1 by omega, pow_succ]; ring
      · rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ,
          Fin.predAbove_of_le_castSucc _ _ hle, Fin.coe_castPred,
          show ((j : ℕ) + 1) + (i : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 by omega, pow_succ]; ring
    simp only [term, inv, Equiv.coe_fn_mk, hface, ← mul_assoc, hsign, neg_mul]
  have hsum_eq : ∑ p : Fin (k + 3) × Fin (k + 2), term p =
      -(∑ p : Fin (k + 3) × Fin (k + 2), term p) := by
    conv_lhs => rw [← Equiv.sum_comp inv term]
    simp [hneg]
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ p, term p = 0 by linear_combination hsum_eq)).resolve_left
    two_ne_zero

/-- Unsigned symmetric coboundary `d^k_{\mathrm{sym}}` (`rem:dsq-zero`(ii)). -/
def symCoboundary (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ)
    (x : OrderedClique G (k + 1)) : ℂ := ∑ i : Fin (k + 2), f (x.face i)

/-- **Remark 3.7(ii)** (`rem:dsq-zero`): `d^2_{\mathrm{sym}} ∘ d^1_{\mathrm{sym}} ≠ 0` on `K_3`. -/
theorem symCoboundary_comp_symCoboundary_ne_zero_witness :
    symCoboundary (⊤ : SimpleGraph (Fin 3)) 1
      (symCoboundary (⊤ : SimpleGraph (Fin 3)) 0 (fun _ ↦ 1)) ≠ 0 := by
  intro h
  let x₂ : OrderedClique (⊤ : SimpleGraph (Fin 3)) 2 := ⟨id, fun _ _ hij ↦ hij⟩
  have hx : symCoboundary (⊤ : SimpleGraph (Fin 3)) 1
      (symCoboundary (⊤ : SimpleGraph (Fin 3)) 0 (fun _ ↦ 1)) x₂ = 0 := congr_fun h x₂
  simp only [symCoboundary, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hx
  norm_num at hx

/-- Formal adjoint (codifferential) `δ^k` mapping `(k + 1)`-cochains to `k`-cochains
(`lem:2-3-1`). -/
def codifferential (S : WeightedFlagComplex V n) (k : ℕ)
    (g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) : ℂ :=
  ((S.weightOnClique x)⁻¹ : ℂ) *
    ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * g (x.insertAt 0 z.1 z.2)
theorem codifferential_def (S : WeightedFlagComplex V n) (k : ℕ)
    (g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    codifferential S k g x = ((S.weightOnClique x)⁻¹ : ℂ) *
      ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
        (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * g (x.insertAt 0 z.1 z.2) := rfl

section CodifferentialLemmas

variable {S : WeightedFlagComplex V n} {k : ℕ}

/-- `codifferential` preserves skew-symmetry (`lem:2-3-1`). -/
theorem isSkewCochain_codifferential {g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ}
    (hg : IsSkewCochain S.graph.toSimpleGraph (k + 1) g) :
    IsSkewCochain S.graph.toSimpleGraph k (codifferential S k g) := by
  let G := S.graph.toSimpleGraph
  intro x π; have hcn := commonNeighbors_permute G x π
  let e : { z : V // z ∈ commonNeighbors G (x.permute π) } ≃ { z : V // z ∈ commonNeighbors G x } :=
    ⟨fun z ↦ ⟨z.1, hcn ▸ z.2⟩, fun z ↦ ⟨z.1, hcn.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let π' : Equiv.Perm (Fin (k + 2)) := Equiv.Perm.decomposeFin.symm (0, π)
  have hsign : Equiv.Perm.sign π' = Equiv.Perm.sign π := by
    simp [π', Equiv.Perm.decomposeFin.symm_sign]
  have hins : ∀ z : { z : V // z ∈ commonNeighbors G (x.permute π) },
      (x.permute π).insertAt 0 z.1 z.2 = (x.insertAt 0 (e z).1 (e z).2).permute π' := fun z ↦ by
    ext p; refine Fin.cases (by simp [π', e]) (fun a ↦ ?_) p
    rw [← Fin.succAbove_zero, OrderedClique.insertAt_apply_succAbove,
      OrderedClique.permute_apply, OrderedClique.permute_apply]
    change x.1 (π a) = (x.insertAt 0 (e z).1 (e z).2).1 (π' a.succ)
    rw [show π' a.succ = (0 : Fin (k + 2)).succAbove (π a) by
      simp [π', Equiv.Perm.decomposeFin_symm_apply_succ], OrderedClique.insertAt_apply_succAbove]
  simp only [codifferential_def, S.weightOnClique_permute]; rw [← e.tsum_eq]
  have hterm : ∀ z : { z : V // z ∈ commonNeighbors G (x.permute π) },
      (S.weightOnClique ((x.permute π).insertAt 0 z.1 z.2) : ℂ) *
        g ((x.permute π).insertAt 0 z.1 z.2) = ((Equiv.Perm.sign π : ℤ) : ℂ) *
        ((S.weightOnClique (x.insertAt 0 (e z).1 (e z).2) : ℂ) *
          g (x.insertAt 0 (e z).1 (e z).2)) := fun z ↦ by
    rw [hins z, S.weightOnClique_permute, hg _ π', hsign]; ring
  simp_rw [hterm, tsum_mul_left]; ring

/-- `codifferential` preserves finite support without any local finiteness assumption on `S`. -/
theorem finite_support_codifferential {g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ}
    (hgsupp : (Function.support g).Finite) :
    (Function.support (codifferential S k g)).Finite := by
  refine (hgsupp.image (fun y ↦ y.face 0)).subset fun x hx ↦ ?_
  have htsum_ne := right_ne_zero_of_mul hx
  obtain ⟨z, hz⟩ : ∃ z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
      g (x.insertAt 0 z.1 z.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact htsum_ne (by simp [hall])
  exact ⟨x.insertAt 0 z.1 z.2, hz, x.face_insertAt_self 0 z.1 z.2⟩

/-- **Lemma 3.8 (`lem:2-3-1`)**: formal adjoint relation `\langle d^k f, g \rangle_{k+1} =
\langle f, δ^k g \rangle_k` for finitely supported skew `(k + 1)`-cochains `g`. -/
theorem tsum_inner_coboundary_eq_codifferential (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    {g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ}
    (hg : IsSkewCochain S.graph.toSimpleGraph (k + 1) g) (hgsupp : (Function.support g).Finite) :
    (((k + 2).factorial : ℝ)⁻¹ : ℂ) *
      ∑' x : OrderedClique S.graph.toSimpleGraph (k + 1),
        (S.weightOnClique x : ℂ) * star (coboundary S.graph.toSimpleGraph k f x) * g x =
    (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
      ∑' y : OrderedClique S.graph.toSimpleGraph k,
        (S.weightOnClique y : ℂ) * star (f y) * codifferential S k g y := by
  classical
  let H : Fin (k + 2) → OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ := fun i x ↦
    (S.weightOnClique x : ℂ) * (((-1 : ℂ) ^ (i : ℕ)) * star (f (x.face i))) * g x
  have hH_sum : ∀ i : Fin (k + 2), Summable (H i) := fun i ↦
    summable_of_ne_finset_zero (s := hgsupp.toFinset) fun x hx ↦ by
      have hgx : g x = 0 := by by_contra hne; exact hx (hgsupp.mem_toFinset.mpr hne)
      simp [H, hgx]
  have hlhs : ∀ x : OrderedClique S.graph.toSimpleGraph (k + 1),
      (S.weightOnClique x : ℂ) * star (coboundary S.graph.toSimpleGraph k f x) * g x =
        ∑ i, H i x := fun x ↦ by
    rw [coboundary_def, Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [H, map_mul, map_pow, map_neg, map_one, Complex.star_def]
  simp_rw [hlhs]; rw [Summable.tsum_finsetSum fun i _ ↦ hH_sum i]
  let K : (Σ y : OrderedClique S.graph.toSimpleGraph k,
      { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph y }) → ℂ := fun p ↦
    star (f p.1) *
      ((S.weightOnClique (p.1.insertAt 0 p.2.1 p.2.2) : ℂ) * g (p.1.insertAt 0 p.2.1 p.2.2))
  have h_each : ∀ i : Fin (k + 2), (∑' x, H i x) = ∑' p, K p := fun i ↦ by
    rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k i).tsum_eq]
    refine tsum_congr fun ⟨y, z, hz⟩ ↦ ?_
    have hsign_i : ((Equiv.Perm.sign i.cycleRange : ℤ) : ℂ) = (-1 : ℂ) ^ (i : ℕ) := by
      rw [Fin.sign_cycleRange]; push_cast; rfl
    have hpow : ((-1 : ℂ) ^ (i : ℕ)) * ((-1 : ℂ) ^ (i : ℕ)) = 1 := by rw [← mul_pow]; norm_num
    simp only [H, K, cliqueExtensionEquiv_apply, y.face_insertAt_self i z hz,
      S.weightOnClique_insertAt_eq y i z hz]
    rw [y.insertAt_eq_insertAt_zero_permute_cycleRange i z hz, hg _ i.cycleRange, hsign_i]
    linear_combination
      (star (f y) * ((S.weightOnClique (y.insertAt 0 z hz) : ℂ) * g (y.insertAt 0 z hz))) * hpow
  simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK_eq : K = H 0 ∘ cliqueExtensionEquiv S.graph.toSimpleGraph k 0 := by
    ext ⟨y, z, hz⟩; simp only [K, H, Function.comp_apply, cliqueExtensionEquiv_apply,
      y.face_insertAt_self 0 z hz, Fin.val_zero, pow_zero, one_mul]; ring
  have hK_sum : Summable K :=
    hK_eq ▸ (cliqueExtensionEquiv S.graph.toSimpleGraph k 0).summable_iff.mpr (hH_sum 0)
  rw [hK_sum.tsum_sigma]
  have hrhs_y : ∀ y : OrderedClique S.graph.toSimpleGraph k,
      (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph y }, K ⟨y, z⟩) =
        (S.weightOnClique y : ℂ) * star (f y) * codifferential S k g y := fun y ↦ by
    have hinv : (S.weightOnClique y : ℂ) * ((S.weightOnClique y)⁻¹ : ℂ) = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (S.weightOnClique_ne_zero hk y))
    simp only [K, tsum_mul_left, codifferential_def]
    linear_combination -star (f y) *
      (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph y },
        (S.weightOnClique (y.insertAt 0 z.1 z.2) : ℂ) * g (y.insertAt 0 z.1 z.2)) * hinv
  simp_rw [hrhs_y]
  have hfac : (((k + 2).factorial : ℝ)⁻¹ : ℂ) * ((k + 2 : ℕ) : ℂ) =
      (((k + 1).factorial : ℝ)⁻¹ : ℂ) := by
    have h1 : (((k + 1).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have h2 : ((k + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.factorial_succ (k + 1)]; push_cast at h2 ⊢; field_simp; ring
  rw [← mul_assoc, hfac]

/-- Uniqueness of the formal adjoint (`lem:2-3-1`) via testing against skew simplex indicators. -/
theorem codifferential_unique (hk : k ≤ n) {h₁ h₂ : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hh₁ : IsSkewCochain S.graph.toSimpleGraph k h₁)
    (hh₂ : IsSkewCochain S.graph.toSimpleGraph k h₂)
    (heq : ∀ f : OrderedClique S.graph.toSimpleGraph k → ℂ,
      IsSkewCochain S.graph.toSimpleGraph k f → (Function.support f).Finite →
        (((k + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' y, (S.weightOnClique y : ℂ) * star (f y) * h₁ y =
        (((k + 1).factorial : ℝ)⁻¹ : ℂ) * ∑' y, (S.weightOnClique y : ℂ) * star (f y) * h₂ y) :
    h₁ = h₂ := by
  ext x₀
  have hx := heq (skewIndicator S.graph.toSimpleGraph k x₀)
    (isSkewCochain_skewIndicator x₀) (finite_support_skewIndicator x₀)
  rw [tsum_skewIndicator_mul x₀ hh₁, tsum_skewIndicator_mul x₀ hh₂] at hx
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (S.weightOnClique_ne_zero hk x₀)) hx

/-- Nilpotency `δ^k ∘ δ^{k+1} = 0` on finitely supported skew cochains (`rem:dsq-zero`). -/
theorem codifferential_comp_codifferential (hk : k + 1 ≤ n)
    {g : OrderedClique S.graph.toSimpleGraph (k + 2) → ℂ}
    (hg : IsSkewCochain S.graph.toSimpleGraph (k + 2) g) (hgsupp : (Function.support g).Finite) :
    codifferential S k (codifferential S (k + 1) g) = 0 := by
  refine codifferential_unique (Nat.le_of_succ_le hk)
    (isSkewCochain_codifferential (isSkewCochain_codifferential hg))
    (isSkewCochain_zero S.graph.toSimpleGraph k) fun f _ _ ↦ ?_
  rw [← tsum_inner_coboundary_eq_codifferential (Nat.le_of_succ_le hk) f
      (isSkewCochain_codifferential hg) (finite_support_codifferential hgsupp),
    ← tsum_inner_coboundary_eq_codifferential hk
      (coboundary S.graph.toSimpleGraph k f) hg hgsupp, coboundary_comp_coboundary]
  simp

end CodifferentialLemmas

/-- Unfolding formula for `skewIndicator`. -/
theorem skewIndicator_def (G : SimpleGraph V) (k : ℕ) (x₀ y : OrderedClique G k) :
    skewIndicator G k x₀ y = by
      classical exact ∑ π : Equiv.Perm (Fin (k + 1)),
        if y = x₀.permute π then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0 := rfl

/-- Unfolding formula for `symCoboundary`. -/
theorem symCoboundary_def (G : SimpleGraph V) (k : ℕ) (f : OrderedClique G k → ℂ)
    (x : OrderedClique G (k + 1)) :
    symCoboundary G k f x = ∑ i : Fin (k + 2), f (x.face i) := rfl

end CoboundaryAndCodifferential

/-! ### 7. Concrete non-degenerate `2`-simplicial witness -/

noncomputable section IntendedDomainWitness

/-- Unit-weighted `2`-simplicial flag complex on `K_3 = (⊤ : SimpleGraph (Fin 3))`. -/
def triangleFlagComplex : WeightedFlagComplex (Fin 3) 2 :=
  WeightedFlagComplex.unit (⊤ : SimpleGraph (Fin 3)) 2 (by norm_num)

theorem isLocallyFinite_triangleFlagComplex : triangleFlagComplex.graph.IsLocallyFinite :=
  fun _ ↦ Set.toFinite _
theorem hasFiniteUpDegrees_triangleFlagComplex : triangleFlagComplex.HasFiniteUpDegrees :=
  isLocallyFinite_triangleFlagComplex.hasFiniteUpDegrees

/-- Concrete `2`-dimensional flag-complex witness verifying that `coboundary` and `codifferential`
are simultaneously non-zero while `d^1 ∘ d^0 = 0` and `δ^0 ∘ δ^1 = 0`. -/
theorem triangleFlagComplex_nontrivial_operators :
    ∃ (f₀ : OrderedClique triangleFlagComplex.graph.toSimpleGraph 0 → ℂ)
      (g₂ : OrderedClique triangleFlagComplex.graph.toSimpleGraph 2 → ℂ),
      IsSkewCochain triangleFlagComplex.graph.toSimpleGraph 0 f₀ ∧
      IsSkewCochain triangleFlagComplex.graph.toSimpleGraph 2 g₂ ∧
      coboundary triangleFlagComplex.graph.toSimpleGraph 0 f₀ ≠ 0 ∧
      coboundary triangleFlagComplex.graph.toSimpleGraph 1
        (coboundary triangleFlagComplex.graph.toSimpleGraph 0 f₀) = 0 ∧
      codifferential triangleFlagComplex 1 g₂ ≠ 0 ∧
      codifferential triangleFlagComplex 0
        (codifferential triangleFlagComplex 1 g₂) = 0 := by
  let G := triangleFlagComplex.graph.toSimpleGraph
  let f₀ : OrderedClique G 0 → ℂ := fun x ↦ (x.1 0 : ℕ)
  have hf₀_skew : IsSkewCochain G 0 f₀ := fun x π ↦ by
    have hπ : π = 1 := Equiv.ext fun i ↦ by rw [Fin.eq_zero (π i), Fin.eq_zero i]; rfl
    subst hπ; simp [f₀]
  have hadj_top : ∀ {a b : Fin 3}, a ≠ b → G.Adj a b := fun {a b} hab ↦ by
    change (WeightedGraph.unit (⊤ : SimpleGraph (Fin 3))).toSimpleGraph.Adj a b
    rwa [WeightedGraph.unit_toSimpleGraph, SimpleGraph.top_adj]
  let x₂ : OrderedClique G 2 := ⟨id, fun _ _ hij ↦ hadj_top hij⟩
  let g₂ := skewIndicator G 2 x₂
  refine ⟨f₀, g₂, hf₀_skew, isSkewCochain_skewIndicator x₂, ?_, coboundary_comp_coboundary _ 0 f₀,
    ?_, codifferential_comp_codifferential (by norm_num) (isSkewCochain_skewIndicator x₂)
      (finite_support_skewIndicator x₂)⟩
  · intro hd
    let e₀₁ : OrderedClique G 1 :=
      ⟨![0, 1], fun i j hij ↦ hadj_top (by fin_cases i <;> fin_cases j <;> simp_all)⟩
    have hval := congr_fun hd e₀₁; rw [coboundary_def, Pi.zero_apply, Fin.sum_univ_two] at hval
    change (-1 : ℂ) ^ 0 * (((e₀₁.face 0).1 0 : ℕ) : ℂ) +
      (-1 : ℂ) ^ 1 * (((e₀₁.face 1).1 0 : ℕ) : ℂ) = 0 at hval
    rw [show (e₀₁.face 0).1 0 = 1 from rfl, show (e₀₁.face 1).1 0 = 0 from rfl] at hval
    norm_num at hval
  · intro hδ
    let e₁₂ : OrderedClique G 1 :=
      ⟨![1, 2], fun i j hij ↦ hadj_top (by fin_cases i <;> fin_cases j <;> simp_all)⟩
    have hval := congr_fun hδ e₁₂; rw [Pi.zero_apply, codifferential_def] at hval
    have hcn : ∀ z : { z : Fin 3 // z ∈ commonNeighbors G e₁₂ }, z.1 = 0 := fun ⟨z, hz⟩ ↦ by
      have h1 : (1 : Fin 3) ≠ z := (hz 0).ne; have h2 : (2 : Fin 3) ≠ z := (hz 1).ne
      fin_cases z <;> simp_all
    have hz0 : (0 : Fin 3) ∈ commonNeighbors G e₁₂ := by
      intro j; fin_cases j
      · exact hadj_top (show (1 : Fin 3) ≠ 0 by decide)
      · exact hadj_top (show (2 : Fin 3) ≠ 0 by decide)
    rw [tsum_eq_single ⟨0, hz0⟩ fun z hz ↦ (hz (Subtype.ext (hcn z))).elim] at hval
    have hins : e₁₂.insertAt 0 0 hz0 = x₂ := by ext i; fin_cases i <;> rfl
    have hw1 : triangleFlagComplex.weightOnClique e₁₂ = 1 :=
      WeightedFlagComplex.unit_weightOnClique (by norm_num) (by norm_num) e₁₂
    have hw2 : triangleFlagComplex.weightOnClique x₂ = 1 :=
      WeightedFlagComplex.unit_weightOnClique (by norm_num) (by norm_num) x₂
    dsimp only at hval; rw [hins, hw1, hw2] at hval; simp [g₂] at hval

end IntendedDomainWitness

end Papers.arxiv_2510_15546
