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

public import Papers.arxiv_2512_21436.PartialGaugingRectangle

/-!
# Single-Fracton No-Go Obstructions and Defect Fusion Rules on the Torus

Formalizes Supplemental Material Sec. III.C, Eq. (`eq:Dxf`), and Eq. (`eqn:EtaDualityFusionOps`):
the global torus plaquette constraint `prod_barePlaquette_eq_one`, single-fracton algebra/unitary/
intertwiner obstructions (`no_algEquiv_singleFracton_map`, `no_unitary_singleFracton_map`,
`no_invertible_plaquetteSum_singleFracton`, $2 \times 2$ trace obstruction), and repaired fusion
operators (`lambdaEtaRowD`, `lambdaEtaColD`, `rectMembraneFusedOp`) proving
$\mathcal{D} \times \eta = \mathcal{D}$ and $\mathcal{D} \times f = \mathcal{D}$.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2512_21436

private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congr_arg ZMod.val h; have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega

section SingleFractonAndDefectFusion

private lemma barePlaquette_comm {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (q₁ q₂ : TorusSite Lx Ly) :
    Commute (barePlaquette q₁) (barePlaquette q₂) := by
  rw [Commute, SemiconjBy, barePlaquette_def, barePlaquette_def, pauliZProd_comm]
private lemma card_gaussAncCorners {Lx Ly : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (p : TorusSite Lx Ly) : (gaussAncCorners p).card = 4 := by
  have hx1 := zmod_one_ne_zero hLx; have hy1 := zmod_one_ne_zero hLy
  refine Finset.card_eq_four.mpr ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, gaussAncCorners_def p⟩ <;>
    intro h <;> first | exact hx1 (by simpa [sub_eq_self] using congrArg Prod.fst h.symm) |
      exact hx1 (by simpa [sub_eq_self] using congrArg Prod.fst h) |
      exact hy1 (by simpa [sub_eq_self] using congrArg Prod.snd h.symm)
private lemma prod_plaquetteCorners_bitSpin {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (x : Fin (Lx * Ly) → Bool) :
    (∏ q : TorusSite Lx Ly, ∏ p ∈ plaquetteCorners q, (bitSpin (x (bareIdx p)) : ℂ)) = 1 := by
  classical
  have h1 : (∏ q : TorusSite Lx Ly, ∏ p ∈ plaquetteCorners q, (bitSpin (x (bareIdx p)) : ℂ)) =
      ∏ q : TorusSite Lx Ly, ∏ p : TorusSite Lx Ly,
        if q ∈ gaussAncCorners p then (bitSpin (x (bareIdx p)) : ℂ) else 1 :=
    Finset.prod_congr rfl fun q _ ↦ by
      rw [← Finset.univ_inter (plaquetteCorners q), ← Finset.prod_ite_mem Finset.univ _]
      exact Finset.prod_congr rfl fun p _ ↦ by simp [mem_plaquetteCorners_iff_mem_gaussAncCorners]
  rw [h1, Finset.prod_comm]; refine Finset.prod_eq_one fun p _ ↦ ?_
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, card_gaussAncCorners hLx hLy,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, bitSpin_sq_complex, one_pow]
/-- Fundamental torus plaquette constraint $\prod_q B_q = 1$ for $L_x, L_y \ge 2$ (SM III.C). -/
theorem prod_barePlaquette_eq_one {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    Finset.univ.noncommProd (barePlaquette (Lx := Lx) (Ly := Ly))
      (fun q₁ _ q₂ _ _ ↦ show Commute (barePlaquette q₁) (barePlaquette q₂) from by
        rw [Commute, SemiconjBy, barePlaquette_def, barePlaquette_def, pauliZProd_comm]) = 1 := by
  classical
  have hrec : ∀ (S : Finset (TorusSite Lx Ly))
      (hS : (↑S : Set (TorusSite Lx Ly)).Pairwise (Function.onFun Commute barePlaquette))
      (ψ : physSpace Lx Ly) (x : Fin (Lx * Ly) → Bool), (S.noncommProd barePlaquette hS ψ).ofLp x
        = (∏ q ∈ S, ∏ p ∈ plaquetteCorners q, (bitSpin (x (bareIdx p)) : ℂ)) * ψ.ofLp x := by
    intro S hS ψ x; induction S using Finset.induction_on with
    | empty => simp
    | insert q S hq ih =>
        rw [Finset.noncommProd_insert_of_notMem S q _ hS hq, mul_apply_eq_comp, barePlaquette_def,
          pauliZProd_apply, ih, Finset.prod_insert hq,
          Finset.prod_image (fun a _ b _ h ↦ bareIdx_inj.mp h), mul_assoc]
  ext ψ x
  exact (hrec Finset.univ _ ψ x).trans
    (by rw [prod_plaquetteCorners_bitSpin hLx hLy x, one_mul]; rfl)
private lemma noncommProd_smul {α R M : Type*} [CommSemiring R] [Semiring M] [Algebra R M]
    (s : Finset α) (c : α → R) (f : α → M)
    (hf : (↑s : Set α).Pairwise (Function.onFun Commute f))
    (hcf : (↑s : Set α).Pairwise (Function.onFun Commute (fun a ↦ c a • f a))) :
    s.noncommProd (fun a ↦ c a • f a) hcf = (∏ a ∈ s, c a) • s.noncommProd f hf := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
        ih (hf.mono (Finset.subset_insert a s)) (hcf.mono (Finset.subset_insert a s)),
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
/-- No algebra automorphism of $\mathcal{B}(\mathcal{H}_{\sf XM})$ flips a single plaquette
$B_{q_f} \mapsto -B_{q_f}$ while fixing all $B_q$ ($q \ne q_f$) (SM III.C). -/
theorem no_algEquiv_singleFracton_map {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (qf : TorusSite Lx Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) ≃ₐ[ℂ]
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Φ (barePlaquette q) = (if q = qf then (-1 : ℂ) else 1) • barePlaquette q := by
  rintro ⟨Φ, hΦ⟩
  have h1 : Finset.univ.noncommProd (fun q ↦ (if q = qf then (-1 : ℂ) else 1) • barePlaquette q)
      (fun q₁ _ q₂ _ _ ↦ ((barePlaquette_comm q₁ q₂).smul_left _).smul_right _) = 1 :=
    calc Finset.univ.noncommProd (fun q ↦ (if q = qf then (-1 : ℂ) else 1) • barePlaquette q) _
        = Finset.univ.noncommProd (fun q ↦ Φ (barePlaquette q))
            (fun q₁ _ q₂ _ _ ↦ (barePlaquette_comm q₁ q₂).map Φ) :=
          Finset.noncommProd_congr rfl (fun q _ ↦ (hΦ q).symm) _
      _ = Φ (Finset.univ.noncommProd barePlaquette _) := (Finset.map_noncommProd _ _ _ Φ).symm
      _ = 1 := (congr_arg Φ (prod_barePlaquette_eq_one hLx hLy)).trans (map_one Φ)
  have h2 : Finset.univ.noncommProd (fun q ↦ (if q = qf then (-1 : ℂ) else 1) • barePlaquette q)
      (fun q₁ _ q₂ _ _ ↦ ((barePlaquette_comm q₁ q₂).smul_left _).smul_right _) =
      (-1 : ℂ) • (1 : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) := by
    refine (noncommProd_smul Finset.univ _ barePlaquette
      (fun q₁ _ q₂ _ _ ↦ barePlaquette_comm q₁ q₂) _).trans ?_
    rw [prod_barePlaquette_eq_one hLx hLy,
      show (∏ q : TorusSite Lx Ly, if q = qf then (-1 : ℂ) else 1) = -1 by
        simp [Finset.prod_ite_eq']]
  have h3 : (-1 : ℂ) • (1 : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) = 1 := h2.symm.trans h1
  rw [neg_one_smul] at h3
  have hv := congr_arg (fun T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly ↦
    (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) h3
  change -(ket (fun _ ↦ false)).ofLp (fun _ ↦ false) =
    (ket (fun _ ↦ false)).ofLp (fun _ ↦ false) at hv
  simp only [ket_apply, ↓reduceIte] at hv; norm_num at hv
/-- No unitary operator on `physSpace Lx Ly` maps `barePlaquette` to a single-fracton
plaquette configuration (SM III.C). -/
theorem no_unitary_singleFracton_map {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (qf : TorusSite Lx Ly) :
    ¬ ∃ U : unitary (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
        (barePlaquette q) = (if q = qf then (-1 : ℂ) else 1) • barePlaquette q :=
  fun ⟨U, hU⟩ ↦ no_algEquiv_singleFracton_map hLx hLy qf
    ⟨(Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U).toAlgEquiv, hU⟩
/-- No star-algebra automorphism maps `barePlaquette` to a single-fracton configuration. -/
theorem no_starAlgEquiv_singleFracton_map {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (qf : TorusSite Lx Ly) :
    ¬ ∃ Φ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) ≃⋆ₐ[ℂ]
        (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      ∀ q, Φ (barePlaquette q) = (if q = qf then (-1 : ℂ) else 1) • barePlaquette q :=
  fun ⟨Φ, hΦ⟩ ↦ no_algEquiv_singleFracton_map hLx hLy qf ⟨Φ.toAlgEquiv, hΦ⟩
/-- Torus single-fracton Hamiltonian $H^{f;q_f}_t$ (positive SM Eq. 3633 sign convention). -/
noncomputable def torusSingleFractonHam (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    (qf : TorusSite Lx Ly) (g : ℝ) : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  ∑ q : TorusSite Lx Ly,
    (((if q = qf then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) • barePlaquette q + (g : ℂ) • physX q)
lemma torusSingleFractonHam_def (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (qf : TorusSite Lx Ly)
    (g : ℝ) : torusSingleFractonHam Lx Ly qf g = ∑ q : TorusSite Lx Ly, (((if q = qf then
      (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) • barePlaquette q + (g : ℂ) • physX q) := by rfl
/-- No invertible operator intertwines $\sum_q B_q$ with $\sum_q (-1)^{\delta_{q, q_f}} B_q$
(SM III.C). -/
theorem no_invertible_plaquetteSum_singleFracton {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (qf : TorusSite Lx Ly) :
    ¬ ∃ T : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly, IsUnit T ∧
        T * (∑ q : TorusSite Lx Ly, barePlaquette q) =
          (∑ q : TorusSite Lx Ly, (if q = qf then (-1 : ℂ) else 1) • barePlaquette q) * T := by
  rintro ⟨T, ⟨u, rfl⟩, hT⟩
  let B : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly := ∑ q : TorusSite Lx Ly, barePlaquette q
  let Bf : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
    ∑ q : TorusSite Lx Ly, (if q = qf then (-1 : ℂ) else 1) • barePlaquette q
  let v₀ : physSpace Lx Ly := ket (fun _ ↦ false)
  let w : physSpace Lx Ly := (u : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) v₀
  have hBv : B v₀ = ((Lx * Ly : ℕ) : ℂ) • v₀ := by
    simp [B, LinearMap.sum_apply, barePlaquette_def, pauliZProd_ket, v₀, Fintype.card_prod,
      ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul]
  have hw_ne : w ≠ 0 := fun hw ↦ ket_ne_zero (fun _ ↦ false) (by
    have h1 : v₀ = (u⁻¹ : (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly)ˣ).val w := by
      change v₀ = ((u⁻¹ * u : _).val) v₀; simp
    rw [hw, map_zero] at h1; exact h1)
  have hBfw : Bf w = ((Lx * Ly : ℕ) : ℂ) • w := by
    change (Bf * (u : _)) v₀ = _; rw [← hT]
    change (u : physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) (B v₀) = _; rw [hBv, map_smul]
  rcases (by by_contra h; push Not at h; exact hw_ne (PiLp.ext h) :
      ∃ x : Fin (Lx * Ly) → Bool, w.ofLp x ≠ 0) with ⟨x, hxne⟩
  let s : TorusSite Lx Ly → ℝ := fun q ↦
    (if q = qf then (-1 : ℝ) else 1) * ∏ p ∈ plaquetteCorners q, bitSpin (x (bareIdx p))
  have hsum_ofLp : ∀ (S : Finset (TorusSite Lx Ly)) (F : TorusSite Lx Ly → physSpace Lx Ly),
      (∑ q ∈ S, F q).ofLp x = ∑ q ∈ S, (F q).ofLp x := fun S F ↦ by
    induction S using Finset.induction_on with
    | empty => rfl | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hsumC : (∑ q : TorusSite Lx Ly, (s q : ℂ)) * w.ofLp x = ((Lx * Ly : ℕ) : ℂ) * w.ofLp x := by
    have hval := congr_arg (fun z : physSpace Lx Ly ↦ z.ofLp x) hBfw
    rw [PiLp.smul_apply, smul_eq_mul] at hval; rw [← hval]
    simp only [Bf, LinearMap.sum_apply, hsum_ofLp, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, barePlaquette_def, pauliZProd_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [s, Finset.prod_image (fun a _ b _ h ↦ bareIdx_inj.mp h), Complex.ofReal_mul,
      Complex.ofReal_prod, mul_assoc]; congr 1; split_ifs <;> simp
  have hsumR : ∑ q : TorusSite Lx Ly, s q = ((Lx * Ly : ℕ) : ℝ) := Complex.ofReal_inj.mp <| by
    simpa [Complex.ofReal_sum, Complex.ofReal_natCast] using mul_right_cancel₀ hxne hsumC
  have hprodR : (∏ q : TorusSite Lx Ly, s q) = -1 := Complex.ofReal_inj.mp <| by
    have h1 : (∏ q : TorusSite Lx Ly, (s q : ℂ)) = (∏ q : TorusSite Lx Ly, if q = qf then
        (-1 : ℂ) else 1) * ∏ q : TorusSite Lx Ly, ∏ p ∈ plaquetteCorners q,
          (bitSpin (x (bareIdx p)) : ℂ) := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun q _ ↦ by
        simp only [s, Complex.ofReal_mul, Complex.ofReal_prod]; congr 1; split_ifs <;> simp
    rw [show (∏ q : TorusSite Lx Ly, if q = qf then (-1 : ℂ) else 1) = -1 by
      simp [Finset.prod_ite_eq'], prod_plaquetteCorners_bitSpin hLx hLy x, mul_one] at h1
    simpa [Complex.ofReal_prod] using h1
  have hs_pm : ∀ q, s q = 1 ∨ s q = -1 := fun q ↦ by
    have hsq : (∏ p ∈ plaquetteCorners q, bitSpin (x (bareIdx p))) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun _ _ ↦ bitSpin_sq _
    rcases sq_eq_one_iff.mp hsq with hp | hp <;> simp only [s] <;> split_ifs <;> simp [hp]
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : TorusSite Lx Ly, s q₀ = -1 := by
    by_contra h; push Not at h
    rw [Finset.prod_eq_one fun q _ ↦ (hs_pm q).resolve_right (h q)] at hprodR; norm_num at hprodR
  have hle : ∑ q ∈ (Finset.univ : Finset (TorusSite Lx Ly)).erase q₀, s q ≤
      ((Lx * Ly : ℕ) : ℝ) - 1 :=
    (Finset.sum_le_sum (f := s) (g := fun _ ↦ (1 : ℝ)) fun q _ ↦ by
      rcases hs_pm q with h | h <;> linarith).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod]; simp only [ZMod.card]
      rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul, Nat.cast_one]
  rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ q₀), hq₀] at hsumR; linarith
private lemma trace_pauliWord_eq_zero {n : ℕ} {sx sz : Finset (Fin n)}
    (h : sx.Nonempty ∨ sz.Nonempty) :
    LinearMap.trace ℂ (QubitSpace n) (pauliXProd sx * pauliZProd sz) = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : unitary (QubitSpace n →ₗ[ℂ] QubitSpace n),
      Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) W
        (pauliXProd sx * pauliZProd sz) = -(pauliXProd sx * pauliZProd sz) := by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      [exact ⟨pauliWordUnitary ∅ {i} (Finset.disjoint_empty_left _),
        by rw [conjStarAlgAut_pauliWordUnitary]; simp [hi]⟩;
       exact ⟨pauliWordUnitary {i} ∅ (Finset.disjoint_empty_right _),
        by rw [conjStarAlgAut_pauliWordUnitary]; simp [hi]⟩]
  have htr : LinearMap.trace ℂ (QubitSpace n) (pauliXProd sx * pauliZProd sz) =
      -LinearMap.trace ℂ (QubitSpace n) (pauliXProd sx * pauliZProd sz) := by
    have h1 := congr_arg (LinearMap.trace ℂ (QubitSpace n)) hW
    rwa [map_neg, Unitary.conjStarAlgAut_apply, LinearMap.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul] at h1
  linear_combination (1 / 2 : ℂ) * htr
private lemma barePlaquette_two_two (q : TorusSite 2 2) :
    barePlaquette q = pauliZProd (Finset.univ.image (bareIdx (Lx := 2) (Ly := 2))) := by
  rw [barePlaquette_def]; congr 2; ext ⟨x, y⟩
  simp only [Finset.mem_univ, iff_true, mem_plaquetteCorners, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, add_zero]; revert q x y; exact by decide
/-- On the $2 \times 2$ torus, `torusSingleFractonHam` and `xuMooreHam` have distinct squared
traces $\mathrm{Tr}(H_f^2) \ne \mathrm{Tr}(H_{\sf XM}^2)$ for every $g \ne 0$ (SM III.C). -/
theorem trace_sq_torusSingleFractonHam_ne_xuMooreHam_two_two (qf : TorusSite 2 2)
    {g : ℝ} (hg : g ≠ 0) :
    LinearMap.trace ℂ (physSpace 2 2) (torusSingleFractonHam 2 2 qf g ^ 2) ≠
      LinearMap.trace ℂ (physSpace 2 2) (xuMooreHam (Lx := 2) (Ly := 2) g ^ 2) := by
  let B₀ : physSpace 2 2 →ₗ[ℂ] physSpace 2 2 :=
    pauliZProd (Finset.univ.image (bareIdx (Lx := 2) (Ly := 2)))
  let Sx : physSpace 2 2 →ₗ[ℂ] physSpace 2 2 := ∑ q : TorusSite 2 2, (g : ℂ) • physX q
  have htrBX : LinearMap.trace ℂ (physSpace 2 2) (B₀ * Sx) = 0 := by
    dsimp only [Sx]; rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, physX_def, ← pauliXProd_singleton,
      pauliZProd_mul_pauliXProd, map_smul, smul_eq_mul,
      trace_pauliWord_eq_zero (Or.inl ⟨bareIdx q, Finset.mem_singleton_self _⟩), mul_zero, mul_zero]
  have hsq_tr : ∀ c : ℂ, LinearMap.trace ℂ (physSpace 2 2) ((c • B₀ + Sx) ^ 2) =
      c ^ 2 * (16 : ℂ) + LinearMap.trace ℂ (physSpace 2 2) (Sx ^ 2) := fun c ↦ by
    have htrXB : LinearMap.trace ℂ (physSpace 2 2) (Sx * B₀) = 0 := by
      rw [LinearMap.trace_mul_comm, htrBX]
    have hexp : (c • B₀ + Sx) ^ 2 = (c ^ 2) • (1 : physSpace 2 2 →ₗ[ℂ] physSpace 2 2) +
        c • (B₀ * Sx) + c • (Sx * B₀) + Sx ^ 2 := by
      rw [sq (c • B₀ + Sx), add_mul, mul_add, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← sq c, pauliZProd_mul_self, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, ← sq Sx]; abel
    rw [hexp]; simp only [map_add, map_smul, smul_eq_mul, htrBX, htrXB, mul_zero, add_zero,
      LinearMap.trace_one, finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; norm_num
  have hxm : xuMooreHam (Lx := 2) (Ly := 2) g = -((4 * (g : ℂ)⁻¹) • B₀ + Sx) := by
    rw [xuMooreHam_def, Finset.sum_add_distrib]; congr 2; simp_rw [barePlaquette_two_two]
    rw [← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      show (g : ℂ)⁻¹ * ((2 * 2 : ℕ) : ℂ) = 4 * (g : ℂ)⁻¹ by push_cast; ring]
  have hfr : torusSingleFractonHam 2 2 qf g = (2 * (g : ℂ)⁻¹) • B₀ + Sx := by
    have hs : (∑ q : TorusSite 2 2, (if q = qf then (-1 : ℂ) else 1)) = 2 := by
      rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
      simp [Finset.card_erase_of_mem, Fintype.card_prod, ZMod.card]; norm_num
    rw [torusSingleFractonHam_def, Finset.sum_add_distrib]; congr 1
    simp_rw [barePlaquette_two_two, ← Finset.sum_smul, ← Finset.sum_mul, hs]; rfl
  rw [hfr, hxm, neg_sq, hsq_tr, hsq_tr]; intro heq; have h1 := add_right_cancel heq
  have hgC : (g : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hg)
  have h2 : (12 : ℂ) * (g : ℂ)⁻¹ ^ 2 * 16 = 0 := by linear_combination -h1
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hgC)) (by norm_num) h2
/-- On the $2 \times 2$ torus, no invertible operator intertwines `xuMooreHam` with
`± torusSingleFractonHam` for $g \ne 0$ (SM III.C). -/
theorem no_invertible_similarity_torusSingleFractonHam_two_two (qf : TorusSite 2 2)
    {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ T : physSpace 2 2 →ₗ[ℂ] physSpace 2 2, IsUnit T ∧
      (T * xuMooreHam (Lx := 2) (Ly := 2) g = torusSingleFractonHam 2 2 qf g * T ∨
        T * xuMooreHam (Lx := 2) (Ly := 2) g = -(torusSingleFractonHam 2 2 qf g) * T) := by
  rintro ⟨T, ⟨u, rfl⟩, hconj⟩
  have hu : (u⁻¹ : (physSpace 2 2 →ₗ[ℂ] physSpace 2 2)ˣ).val *
      (u : physSpace 2 2 →ₗ[ℂ] physSpace 2 2) = 1 := by simp
  have hpow : ∀ A : physSpace 2 2 →ₗ[ℂ] physSpace 2 2,
      ((u : _) * A * (u⁻¹ : (physSpace 2 2 →ₗ[ℂ] physSpace 2 2)ˣ).val) ^ 2 =
      (u : _) * A ^ 2 * (u⁻¹ : (physSpace 2 2 →ₗ[ℂ] physSpace 2 2)ˣ).val := fun A ↦ by
    simp only [sq, mul_assoc]; rw [← mul_assoc (u⁻¹ : _).val, hu, one_mul]
  have hsq : torusSingleFractonHam 2 2 qf g ^ 2 =
      (u : physSpace 2 2 →ₗ[ℂ] physSpace 2 2) * xuMooreHam (Lx := 2) (Ly := 2) g ^ 2 *
        (u⁻¹ : (physSpace 2 2 →ₗ[ℂ] physSpace 2 2)ˣ).val := by
    rcases hconj with h | h
    · rw [← hpow]; congr 1; rw [h, mul_assoc]; simp
    · rw [← neg_sq (torusSingleFractonHam 2 2 qf g),
        show -(torusSingleFractonHam 2 2 qf g) = (u : _) * xuMooreHam (Lx := 2) (Ly := 2) g *
          (u⁻¹ : (physSpace 2 2 →ₗ[ℂ] physSpace 2 2)ˣ).val by rw [h, mul_assoc]; simp, hpow]
  have htr : LinearMap.trace ℂ (physSpace 2 2) (torusSingleFractonHam 2 2 qf g ^ 2) =
      LinearMap.trace ℂ (physSpace 2 2) (xuMooreHam (Lx := 2) (Ly := 2) g ^ 2) := by
    rw [hsq, LinearMap.trace_mul_comm, ← mul_assoc, hu, one_mul]
  exact trace_sq_torusSingleFractonHam_ne_xuMooreHam_two_two qf hg htr
/-- For general $L_x, L_y \ge 2$ and $g \ne 0$, no unitary preserving $\sum_q X_q$ maps
`- xuMooreHam g` to `torusSingleFractonHam Lx Ly qf g` (SM III.C). -/
theorem no_unitary_plaquette_preserving_singleFracton_ham {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (qf : TorusSite Lx Ly) {g : ℝ} (hg : g ≠ 0) :
    ¬ ∃ U : unitary (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly),
      Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
          (∑ q : TorusSite Lx Ly, physX q) = (∑ q : TorusSite Lx Ly, physX q) ∧
        Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
          (-xuMooreHam g) = torusSingleFractonHam Lx Ly qf g := by
  rintro ⟨U, hX, hH⟩
  rw [xuMooreHam_def, neg_neg, Finset.sum_add_distrib, map_add,
    torusSingleFractonHam_def, Finset.sum_add_distrib] at hH
  have hXs : Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
      (∑ q : TorusSite Lx Ly, (g : ℂ) • physX q) = ∑ q : TorusSite Lx Ly, (g : ℂ) • physX q := by
    simp_rw [← Finset.smul_sum, map_smul, hX]
  rw [hXs] at hH; have hB := add_right_cancel hH
  have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hB' : Unitary.conjStarAlgAut ℂ (physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly) U
      (∑ q : TorusSite Lx Ly, barePlaquette q) =
      ∑ q : TorusSite Lx Ly, (if q = qf then (-1 : ℂ) else 1) • barePlaquette q := by
    have h1 := congr_arg ((g : ℂ) • ·) hB
    rw [← map_smul] at h1; simp only [Finset.smul_sum, smul_smul] at h1
    rwa [Finset.sum_congr rfl (fun q _ ↦ by rw [mul_inv_cancel₀ hgC, one_smul] :
        ∀ q ∈ Finset.univ, ((g : ℂ) * (g : ℂ)⁻¹) • barePlaquette q = barePlaquette q),
      Finset.sum_congr rfl (fun q _ ↦ by rw [mul_left_comm, mul_inv_cancel₀ hgC, mul_one] :
        ∀ q ∈ Finset.univ, ((g : ℂ) * ((if q = qf then (-1 : ℂ) else 1) * (g : ℂ)⁻¹)) •
          barePlaquette q = (if q = qf then (-1 : ℂ) else 1) • barePlaquette q)] at h1
  exact no_invertible_plaquetteSum_singleFracton hLx hLy qf
    ⟨(U : _), ⟨⟨(U : _), ((star U : unitary _) : _), by simp, by simp⟩, rfl⟩,
      by rw [← hB', Unitary.conjStarAlgAut_apply, mul_assoc, Unitary.coe_star_mul_self, mul_one]⟩

section DefectFusionOperators

private lemma card_Ioc_pair_inter_even (a x₁ x₂ : ℕ) (hx : x₁ < x₂) :
    Even ({a, a + 1} ∩ Finset.Ioc x₁ x₂).card ↔ ¬ (a = x₁ ∨ a = x₂) := by
  by_cases h1 : a = x₁ ∨ a = x₂
  · rcases h1 with rfl | rfl <;>
      [rw [show {a, a + 1} ∩ Finset.Ioc a x₂ = {a + 1} by ext; simp; omega];
       rw [show {a, a + 1} ∩ Finset.Ioc x₁ a = {a} by ext; simp; omega]] <;> simp
  · by_cases h2 : x₁ < a ∧ a < x₂
    · rw [show {a, a + 1} ∩ Finset.Ioc x₁ x₂ = {a, a + 1} by ext; simp; omega,
        Finset.card_pair (by omega)]; simp [h1]
    · rw [show {a, a + 1} ∩ Finset.Ioc x₁ x₂ = ∅ by ext; simp; omega]; simp [h1]
private lemma neg_one_pow_rect_inter {x₁ x₂ y₁ y₂ a b : ℕ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    (-1 : ℂ) ^ ((Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂) ∩ natPlaqCorners (a, b)).card =
      if (a = x₁ ∨ a = x₂) ∧ (b = y₁ ∨ b = y₂) then -1 else 1 := by
  have hinter : (Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂) ∩ natPlaqCorners (a, b) =
      ({a, a + 1} ∩ Finset.Ioc x₁ x₂) ×ˢ ({b, b + 1} ∩ Finset.Ioc y₁ y₂) := by
    ext ⟨u, v⟩; simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_Ioc,
      natPlaqCorners_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  simp only [hinter, Finset.card_product, neg_one_pow_eq_ite, Nat.even_mul,
    card_Ioc_pair_inter_even a x₁ x₂ hx, card_Ioc_pair_inter_even b y₁ y₂ hy]
  split_ifs <;> tauto
private lemma card_rect_image_inter_plaquetteCorners {Lx Ly x₁ x₂ y₁ y₂ a b : ℕ}
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (ha : a < Lx) (hb : b < Ly) (hx2 : x₂ < Lx) (hy2 : y₂ < Ly) :
    ((Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂).image (torusSiteOfNat Lx Ly) ∩
        plaquetteCorners (torusSiteOfNat Lx Ly (a, b))).card =
      ((Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂) ∩ natPlaqCorners (a, b)).card := by
  have hval : ∀ {u v L : ℕ}, 0 < v → v < L → u ≤ L → (u : ZMod L) = (v : ZMod L) → u = v := by
    intro u v L hv0 hvL huL h; have : NeZero L := ⟨by omega⟩
    have hlt : u < L := by
      by_contra hge; rw [show u = L by omega, ZMod.natCast_self] at h
      have hz := congr_arg ZMod.val h.symm
      rw [ZMod.val_natCast_of_lt hvL, ZMod.val_zero] at hz; omega
    have h1 := congr_arg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hvL] at h1
  have himg : ((Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂).image (torusSiteOfNat Lx Ly) ∩
      plaquetteCorners (torusSiteOfNat Lx Ly (a, b))) =
      ((Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂) ∩ natPlaqCorners (a, b)).image
        (torusSiteOfNat Lx Ly) := by
    rw [← image_natPlaqCorners_torusSiteOfNat]; ext q
    simp only [Finset.mem_inter, Finset.mem_image]
    refine ⟨?_, fun ⟨w, ⟨h1, h2⟩, h⟩ ↦ ⟨⟨w, h1, h⟩, ⟨w, h2, h⟩⟩⟩
    rintro ⟨⟨v, hv, hqv⟩, ⟨w, hw, hqw⟩⟩; refine ⟨w, ⟨?_, hw⟩, hqw⟩
    have hvw := hqw.trans hqv.symm
    simp only [Finset.mem_product, Finset.mem_Ioc] at hv
    simp only [natPlaqCorners_def, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [torusSiteOfNat_def, Prod.mk.injEq] at hvw
    have hwb : w.1 ≤ Lx ∧ w.2 ≤ Ly := by
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    rw [Prod.ext (hval (by omega) (by omega) hwb.1 hvw.1) (hval (by omega) (by omega) hwb.2 hvw.2)]
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr hv.1, Finset.mem_Ioc.mpr hv.2⟩
  rw [himg]; refine Finset.card_image_of_injOn fun u hu v hv heq ↦ ?_
  have hu' := (Finset.mem_inter.mp hu).2; have hv' := (Finset.mem_inter.mp hv).2
  simp only [natPlaqCorners_def, Finset.mem_insert, Finset.mem_singleton] at hu' hv'
  simp only [torusSiteOfNat_def, Prod.mk.injEq] at heq
  have hx1 := zmod_one_ne_zero hLx; have hy1 := zmod_one_ne_zero hLy
  rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
    (first | rfl | exact absurd (by simpa using heq.1) hx1 |
      exact absurd (by simpa using heq.2) hy1)
private lemma torusSite_eq_torusSiteOfNat_iff {Lx Ly a b : ℕ} [NeZero Lx] [NeZero Ly]
    (ha : a < Lx) (hb : b < Ly) (q : TorusSite Lx Ly) :
    q = torusSiteOfNat Lx Ly (a, b) ↔ q.1.val = a ∧ q.2.val = b :=
  ⟨fun h ↦ by subst h; simp [torusSiteOfNat_def, ZMod.val_natCast_of_lt ha,
      ZMod.val_natCast_of_lt hb],
   fun ⟨h1, h2⟩ ↦ by
     ext <;> [rw [← ZMod.natCast_zmod_val q.1, h1]; rw [← ZMod.natCast_zmod_val q.2, h2]] <;>
       simp [torusSiteOfNat_def]⟩
private noncomputable def signedPartHam (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (sInt : ℕ × ℕ → ℂ) (sExt : TorusSite Lx Ly → ℂ) (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  (∑ p ∈ pgPlaqSites Qx Qy Sx Sy,
      (sInt p * (g⁻¹ : ℂ)) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
    (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy,
      (sExt q * (g⁻¹ : ℂ)) • pgBarePlaquette q) +
    (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
      pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
      pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
    (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q)
private lemma signedPartHam_one_one (Lx Ly Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1) (fun _ ↦ 1) g =
      partGaugedProjHam Lx Ly Qx Qy Sx Sy g := by simp [signedPartHam, partGaugedProjHam_def]
private lemma rectXProd_disjoint {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (rect Sz : Finset (ℕ × ℕ)) :
    Disjoint (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)))
      (Sz.image (pgAncIdx Qx Qy)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
  rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩; exact pgPhysIdx_ne_pgAncIdx Qx Qy _ p hp.symm
private lemma commute_rectXProd_partGaussOp {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (rect Sz : Finset (ℕ × ℕ)) (v : ℕ × ℕ) :
    Commute (pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))) *
        pauliZProd (Sz.image (pgAncIdx Qx Qy))) (partGaussOp Qx Qy v) := by
  have hX : Commute (pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)))
        * pauliZProd (Sz.image (pgAncIdx Qx Qy))) (pgX (torusSiteOfNat Lx Ly v)) := by
    rw [pgX_def, ← pauliXProd_singleton, ← mul_one (pauliXProd {_}), ← pauliZProd_empty]
    exact commute_disjointPauliWord (by rw [Finset.inter_empty,
      singleton_inter_image_empty fun p _ hp ↦ pgAncIdx_ne_pgPhysIdx Qx Qy p _ hp])
  have hZ : ∀ p : ℕ × ℕ, Commute (pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly)
        (Sx := Sx) (Sy := Sy))) * pauliZProd (Sz.image (pgAncIdx Qx Qy))) (pgAncZ Qx Qy p) :=
      fun p ↦ by
    rw [pgAncZ_def, ← pauliZProd_singleton, ← one_mul (pauliZProd {_}), ← pauliXProd_empty]
    exact commute_disjointPauliWord (by rw [Finset.empty_inter, Finset.inter_comm,
      singleton_inter_image_empty fun _ _ hw ↦ pgPhysIdx_ne_pgAncIdx Qx Qy _ p hw])
  rw [partGaussOp_def]
  exact (((hX.mul_right (hZ _)).mul_right (hZ _)).mul_right (hZ _)).mul_right (hZ _)
private lemma commute_rectXProd_projPartGauss {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (rect Sz : Finset (ℕ × ℕ)) :
    Commute (pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))) *
        pauliZProd (Sz.image (pgAncIdx Qx Qy))) (projPartGauss Lx Ly Qx Qy Sx Sy) := by
  rw [projPartGauss_def]; exact Finset.noncommProd_commute _ _ _ _ fun v _ ↦
    ((Commute.one_right _).add_right (commute_rectXProd_partGaussOp rect Sz v)).smul_right _
private lemma conj_rectXProd_signedPartHam {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ < Lx) (hy₂ : y₂ < Ly)
    (Sz : Finset (ℕ × ℕ)) (hSz : Sz ⊆ pgPlaqSites Qx Qy Sx Sy)
    (sInt : ℕ × ℕ → ℂ) (sExt : TorusSite Lx Ly → ℂ) (g : ℝ) :
    let rect := Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂
    let U := pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))) *
      pauliZProd (Sz.image (pgAncIdx Qx Qy))
    U * signedPartHam Lx Ly Qx Qy Sx Sy sInt sExt g * U =
      signedPartHam Lx Ly Qx Qy Sx Sy
        (fun p ↦ sInt p * if (p.1 = x₁ ∨ p.1 = x₂) ∧ (p.2 = y₁ ∨ p.2 = y₂) then
          (if p ∈ Sz then 1 else -1) else (if p ∈ Sz then -1 else 1))
        (fun q ↦ sExt q * if (q.1.val = x₁ ∨ q.1.val = x₂) ∧
          (q.2.val = y₁ ∨ q.2.val = y₂) then -1 else 1) g := by
  intro rect U; have hLx : 2 ≤ Lx := by omega
  have hLy : 2 ≤ Ly := by omega
  let sx := rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))
  let sz := Sz.image (pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy))
  let uU := pauliWordUnitary sx sz (rectXProd_disjoint rect Sz)
  have hsx' : sx = (rect.image (torusSiteOfNat Lx Ly)).image pgPhysIdx := by
    dsimp only [sx]; rw [Finset.image_image]; rfl
  have hconj : ∀ A : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy,
      U * A * U = Unitary.conjStarAlgAut ℂ _ uU A := fun A ↦ by
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_pauliWordUnitary,
      coe_pauliWordUnitary]
  rw [hconj, signedPartHam, signedPartHam, map_add, map_add, map_add, map_sum, map_sum, map_sum,
    map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_smul, ← pgBarePlaquette_mul_pgAncX_eq hQx hQy hp, pgBarePlaquette_def, pgAncX_def]
    have hswap := pauliZProd_mul_pauliXProd_of_disjoint (singleton_inter_image_empty
      (fun w _ ↦ pgPhysIdx_ne_pgAncIdx (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) Qx Qy w p) :
      ({pgAncIdx Qx Qy p} : Finset _) ∩
        ((plaquetteCorners (torusSiteOfNat Lx Ly p)).image pgPhysIdx) = ∅)
    rw [← pauliXProd_singleton (pgAncIdx Qx Qy p), hswap]; dsimp only [uU]
    rw [conjStarAlgAut_pauliWordUnitary, ← hswap, pauliXProd_singleton, ← pgBarePlaquette_def,
      ← pgAncX_def, pgBarePlaquette_mul_pgAncX_eq hQx hQy hp, smul_smul]; congr 1
    have h1 : (sx ∩ (plaquetteCorners (torusSiteOfNat Lx Ly p)).image pgPhysIdx).card =
        (rect ∩ natPlaqCorners p).card := by
      rw [hsx', ← Finset.image_inter _ _ (pgPhysIdx_injective Lx Ly Sx Sy),
        Finset.card_image_of_injective _ (pgPhysIdx_injective Lx Ly Sx Sy)]
      simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at hp
      exact card_rect_image_inter_plaquetteCorners hLx hLy (by omega) (by omega) hx₂ hy₂
    have h2 : ({pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p} ∩ sz).card =
        if p ∈ Sz then 1 else 0 := by
      rw [show ({pgAncIdx (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p} ∩ sz) =
          if p ∈ Sz then {pgAncIdx Qx Qy p} else ∅ from
        singleton_inter_image_of_injOn hp hSz (pgAncIdx_injOn Qx Qy Sx Sy)]
      split_ifs <;> simp
    rw [h1, h2, pow_add, neg_one_pow_rect_inter hx hy,
      show (-1 : ℂ) ^ (if p ∈ Sz then 1 else 0) = if p ∈ Sz then -1 else 1 by split_ifs <;> simp]
    ring_nf; split_ifs <;> ring
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, pgBarePlaquette_def, ← one_mul (pauliZProd _), ← pauliXProd_empty]
    dsimp only [uU]; rw [conjStarAlgAut_pauliWordUnitary, pauliXProd_empty, one_mul,
      ← pgBarePlaquette_def, smul_smul]; congr 1
    have hq : q = torusSiteOfNat Lx Ly (q.1.val, q.2.val) := by ext <;> simp [torusSiteOfNat_def]
    have h1 : (sx ∩ (plaquetteCorners q).image pgPhysIdx).card =
        (rect ∩ natPlaqCorners (q.1.val, q.2.val)).card := by
      rw [hsx', ← Finset.image_inter _ _ (pgPhysIdx_injective Lx Ly Sx Sy),
        Finset.card_image_of_injective _ (pgPhysIdx_injective Lx Ly Sx Sy)]
      conv_lhs => rw [hq]
      exact card_rect_image_inter_plaquetteCorners hLx hLy (ZMod.val_lt q.1) (ZMod.val_lt q.2)
        hx₂ hy₂
    rw [Finset.empty_inter, Finset.card_empty, add_zero, h1, neg_one_pow_rect_inter hx hy]; ring
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfix : ∀ u : ℕ × ℕ, Unitary.conjStarAlgAut ℂ _ uU (pgTildeZ Qx Qy u) =
        pgTildeZ Qx Qy u := fun u ↦ by
      rw [pgTildeZ_def, pgAncZ_def]; refine conj_pauliWord_Z _ _ fun hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨_, _, hw⟩; exact pgPhysIdx_ne_pgAncIdx Qx Qy _ u hw
    simp only [map_smul, map_mul, hfix]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, pgX_def]; congr 1; refine conj_pauliWord_X _ _ fun hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨p, _, hp⟩; exact pgAncIdx_ne_pgPhysIdx Qx Qy p q hp
private lemma conj_rectXProd_defect {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ < Lx) (hy₂ : y₂ < Ly)
    (Sz : Finset (ℕ × ℕ)) (hSz : Sz ⊆ pgPlaqSites Qx Qy Sx Sy)
    (c₁ c₂ d₁ d₂ : ℕ × ℕ) (hc₁ : c₁.1 < Lx ∧ c₁.2 < Ly) (hc₂ : c₂.1 < Lx ∧ c₂.2 < Ly)
    (hd₁ : d₁ ∈ pgPlaqSites Qx Qy Sx Sy) (hd₂ : d₂ ∈ pgPlaqSites Qx Qy Sx Sy)
    (h4 : ∀ a b : ℕ, (a = x₁ ∨ a = x₂) ∧ (b = y₁ ∨ b = y₂) ↔
      (a, b) = c₁ ∨ (a, b) = c₂ ∨ (a, b) = d₁ ∨ (a, b) = d₂) (sInt' : ℕ × ℕ → ℂ)
    (hInt : ∀ p ∈ pgPlaqSites Qx Qy Sx Sy,
      (if (p.1 = x₁ ∨ p.1 = x₂) ∧ (p.2 = y₁ ∨ p.2 = y₂) then
        (if p ∈ Sz then (1 : ℂ) else -1) else (if p ∈ Sz then -1 else 1)) = sInt' p) (g : ℝ) :
    let rect := Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂
    let U := pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))) *
      pauliZProd (Sz.image (pgAncIdx Qx Qy))
    U * signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1)
        (fun q ↦ if q = torusSiteOfNat Lx Ly c₁ ∨ q = torusSiteOfNat Lx Ly c₂ then -1 else 1)
        g * U = signedPartHam Lx Ly Qx Qy Sx Sy sInt' (fun _ ↦ 1) g := by
  intro rect U; rw [conj_rectXProd_signedPartHam hQx hQy hx hy hx₂ hy₂ Sz hSz]
  simp only [signedPartHam, one_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [hInt p hp]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqnot := (Finset.mem_sdiff.mp hq).2
    rw [pgPlaqTorusSites_def] at hqnot
    have hd1_lt : d₁.1 < Lx ∧ d₁.2 < Ly := by
      simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at hd₁; omega
    have hd2_lt : d₂.1 < Lx ∧ d₂.2 < Ly := by
      simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at hd₂; omega
    have heq : (q = torusSiteOfNat Lx Ly c₁ ∨ q = torusSiteOfNat Lx Ly c₂) ↔
        (q.1.val = x₁ ∨ q.1.val = x₂) ∧ (q.2.val = y₁ ∨ q.2.val = y₂) := by
      rw [torusSite_eq_torusSiteOfNat_iff hc₁.1 hc₁.2,
        torusSite_eq_torusSiteOfNat_iff hc₂.1 hc₂.2, h4 q.1.val q.2.val]
      simp only [Prod.ext_iff]; refine ⟨by tauto, ?_⟩
      rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ((torusSite_eq_torusSiteOfNat_iff hd1_lt.1 hd1_lt.2 q).mpr h ▸
          Finset.mem_image_of_mem _ hd₁) hqnot
      · exact absurd ((torusSite_eq_torusSiteOfNat_iff hd2_lt.1 hd2_lt.2 q).mpr h ▸
          Finset.mem_image_of_mem _ hd₂) hqnot
    simp only [heq]; split_ifs <;> simp
private lemma mem_pgPlaq {Qx Qy Sx Sy a b : ℕ} (ha1 : Qx ≤ a) (ha2 : a < Qx + Sx)
    (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) : (a, b) ∈ pgPlaqSites Qx Qy Sx Sy := by
  simp [pgPlaqSites_def, ha1, ha2, hb1, hb2]
private lemma conj_rectXProd_pair {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ < x₂) (hy : y₁ < y₂) (hx₂ : x₂ < Lx) (hy₂ : y₂ < Ly)
    (c₁ c₂ d₁ d₂ : ℕ × ℕ) (hc₁ : c₁.1 < Lx ∧ c₁.2 < Ly) (hc₂ : c₂.1 < Lx ∧ c₂.2 < Ly)
    (hc₁' : c₁ ∉ pgPlaqSites Qx Qy Sx Sy) (hc₂' : c₂ ∉ pgPlaqSites Qx Qy Sx Sy)
    (hd₁ : d₁ ∈ pgPlaqSites Qx Qy Sx Sy) (hd₂ : d₂ ∈ pgPlaqSites Qx Qy Sx Sy)
    (h4 : ∀ a b : ℕ, (a = x₁ ∨ a = x₂) ∧ (b = y₁ ∨ b = y₂) ↔
      (a, b) = c₁ ∨ (a, b) = c₂ ∨ (a, b) = d₁ ∨ (a, b) = d₂) (g : ℝ) :
    let rect := Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂
    let U := pauliXProd (rect.image (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy))) *
      pauliZProd (({d₁, d₂} : Finset (ℕ × ℕ)).image (pgAncIdx Qx Qy))
    U * signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1)
        (fun q ↦ if q = torusSiteOfNat Lx Ly c₁ ∨ q = torusSiteOfNat Lx Ly c₂ then -1 else 1)
        g * U = partGaugedProjHam Lx Ly Qx Qy Sx Sy g := by
  rw [← signedPartHam_one_one]
  refine conj_rectXProd_defect hQx hQy hx hy hx₂ hy₂ {d₁, d₂} (fun p hp ↦ ?_)
    c₁ c₂ d₁ d₂ hc₁ hc₂ hd₁ hd₂ h4 _ (fun p hp ↦ ?_) g
  · rcases Finset.mem_insert.mp hp with rfl | hp' <;>
      [exact hd₁; exact (Finset.mem_singleton.mp hp') ▸ hd₂]
  · have hp4 : ((p.1 = x₁ ∨ p.1 = x₂) ∧ (p.2 = y₁ ∨ p.2 = y₂)) ↔
        p = c₁ ∨ p = c₂ ∨ p = d₁ ∨ p = d₂ := by simpa [Prod.ext_iff] using h4 p.1 p.2
    have hnc1 : p ≠ c₁ := fun h ↦ hc₁' (h ▸ hp)
    have hnc2 : p ≠ c₂ := fun h ↦ hc₂' (h ▸ hp)
    by_cases hd : p = d₁ ∨ p = d₂
    · simp [hp4.mpr (by tauto), show p ∈ ({d₁, d₂} : Finset _) by simp [hd]]
    · simp [show ¬ ((p.1 = x₁ ∨ p.1 = x₂) ∧ (p.2 = y₁ ∨ p.2 = y₂)) by
        rw [hp4]; rintro (rfl | rfl | rfl | rfl) <;> tauto,
        show p ∉ ({d₁, d₂} : Finset _) by simp [hd]]
/-- Repaired horizontal $\eta^{\mathrm{row}}$-duality fusion operator
$\lambda(\eta^{\mathrm{row}}_{i,j}, \mathcal{D}_Q)$ (SM III.C Eq. `eqn:EtaDualityFusionOps`). -/
def lambdaEtaRowD (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliXProd ((Finset.Ioc i Qx).image (fun k ↦ pgPhysIdx (torusSiteOfNat Lx Ly (k, j)))) *
    pgAncZ Qx Qy (Qx, j - 1) * pgAncZ Qx Qy (Qx, j)
lemma lambdaEtaRowD_def (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] : lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy =
    pauliXProd ((Finset.Ioc i Qx).image (fun k ↦ pgPhysIdx (torusSiteOfNat Lx Ly (k, j)))) *
      pgAncZ Qx Qy (Qx, j - 1) * pgAncZ Qx Qy (Qx, j) := by rfl
/-- Repaired vertical $\eta^{\mathrm{col}}$-duality fusion operator
$\lambda(\eta^{\mathrm{col}}_{i,j}, \mathcal{D}_Q)$ (SM III.C Eq. `eqn:EtaDualityFusionOps`). -/
def lambdaEtaColD (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliXProd ((Finset.Ioc j Qy).image (fun k ↦ pgPhysIdx (torusSiteOfNat Lx Ly (i, k)))) *
    pgAncZ Qx Qy (i - 1, Qy) * pgAncZ Qx Qy (i, Qy)
lemma lambdaEtaColD_def (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] : lambdaEtaColD Lx Ly i j Qx Qy Sx Sy =
    pauliXProd ((Finset.Ioc j Qy).image (fun k ↦ pgPhysIdx (torusSiteOfNat Lx Ly (i, k)))) *
      pgAncZ Qx Qy (i - 1, Qy) * pgAncZ Qx Qy (i, Qy) := by rfl
/-- Combined duality defect + horizontal $\eta^{\mathrm{row}}_{i,j}$ defect Hamiltonian. -/
noncomputable def etaRowDefectPartHam (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1) (fun q ↦
    if q = torusSiteOfNat Lx Ly (i, j - 1) ∨ q = torusSiteOfNat Lx Ly (i, j) then -1 else 1) g
lemma etaRowDefectPartHam_def (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) : etaRowDefectPartHam Lx Ly i j Qx Qy Sx Sy g =
    (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, (g⁻¹ : ℂ) •
        (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
      (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, ((if q = torusSiteOfNat Lx Ly
        (i, j - 1) ∨ q = torusSiteOfNat Lx Ly (i, j) then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) •
          pgBarePlaquette q) +
      (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
        pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
        pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
      (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q) := by
  simp [etaRowDefectPartHam, signedPartHam]
/-- Combined duality defect + vertical $\eta^{\mathrm{col}}_{i,j}$ defect Hamiltonian. -/
noncomputable def etaColDefectPartHam (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1) (fun q ↦
    if q = torusSiteOfNat Lx Ly (i - 1, j) ∨ q = torusSiteOfNat Lx Ly (i, j) then -1 else 1) g
lemma etaColDefectPartHam_def (Lx Ly i j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) : etaColDefectPartHam Lx Ly i j Qx Qy Sx Sy g =
    (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, (g⁻¹ : ℂ) •
        (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
      (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, ((if q = torusSiteOfNat Lx Ly
        (i - 1, j) ∨ q = torusSiteOfNat Lx Ly (i, j) then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) •
          pgBarePlaquette q) +
      (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
        pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
        pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
      (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q) := by
  simp [etaColDefectPartHam, signedPartHam]
/-- Rectangular membrane operator $\prod_{i < k \le a, j < l \le b} X_{(k,l)}$. -/
def rectMembraneOp (Lx Ly i a j b Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image
    (fun w ↦ pgPhysIdx (torusSiteOfNat Lx Ly w)))
lemma rectMembraneOp_def (Lx Ly i a j b Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] :
    rectMembraneOp Lx Ly i a j b Sx Sy =
    pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image
      (fun w ↦ pgPhysIdx (torusSiteOfNat Lx Ly w))) := by rfl
/-- Fused fracton-duality membrane operator
$\lambda(\mathcal{D}_R, f_{(i,j)}, f_{(a,j)}) = \mathrm{rectMembraneOp} \cdot \sigma^z_{(i,b)}
\sigma^z_{(a,b)}$. -/
def rectMembraneFusedOp (Lx Ly i a j b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] : partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  rectMembraneOp Lx Ly i a j b Sx Sy * pgAncZ Qx Qy (i, b) * pgAncZ Qx Qy (a, b)
lemma rectMembraneFusedOp_def (Lx Ly i a j b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] : rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy =
    rectMembraneOp Lx Ly i a j b Sx Sy * pgAncZ Qx Qy (i, b) * pgAncZ Qx Qy (a, b) := by rfl
/-- Duality-defect Hamiltonian hosting exterior fractons at $(i, j)$ and $(a, j)$. -/
noncomputable def twoFractonPartHam (Lx Ly i a j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  signedPartHam Lx Ly Qx Qy Sx Sy (fun _ ↦ 1) (fun q ↦
    if q = torusSiteOfNat Lx Ly (i, j) ∨ q = torusSiteOfNat Lx Ly (a, j) then -1 else 1) g
lemma twoFractonPartHam_def (Lx Ly i a j Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) : twoFractonPartHam Lx Ly i a j Qx Qy Sx Sy g =
    (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, (g⁻¹ : ℂ) •
        (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
      (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, ((if q = torusSiteOfNat Lx Ly
        (i, j) ∨ q = torusSiteOfNat Lx Ly (a, j) then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) •
          pgBarePlaquette q) +
      (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
        pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
        pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
      (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q) := by
  simp [twoFractonPartHam, signedPartHam]
/-- Duality-defect Hamiltonian with interior $\tilde Z$ defects at $(i, b)$ and $(a, b)$. -/
noncomputable def twoZDefectPartHam (Lx Ly i a b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) :
    partGaugedSpace Lx Ly Sx Sy →ₗ[ℂ] partGaugedSpace Lx Ly Sx Sy :=
  signedPartHam Lx Ly Qx Qy Sx Sy (fun p ↦ if p = (i, b) ∨ p = (a, b) then -1 else 1)
    (fun _ ↦ 1) g
lemma twoZDefectPartHam_def (Lx Ly i a b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (g : ℝ) : twoZDefectPartHam Lx Ly i a b Qx Qy Sx Sy g =
    (∑ p ∈ pgPlaqSites Qx Qy Sx Sy, ((if p = (i, b) ∨ p = (a, b) then (-1 : ℂ) else 1) *
        (g⁻¹ : ℂ)) • (pgTildeX Qx Qy Sx Sy p * pgBoundaryZProd Lx Ly Qx Qy Sx Sy p)) +
      (∑ q ∈ Finset.univ \ pgPlaqTorusSites Lx Ly Qx Qy Sx Sy, (g⁻¹ : ℂ) • pgBarePlaquette q) +
      (∑ v ∈ pgInteriorVerts Qx Qy Sx Sy, (g : ℂ) • (pgTildeZ Qx Qy v *
        pgTildeZ Qx Qy (v.1 - 1, v.2) * pgTildeZ Qx Qy (v.1, v.2 - 1) *
        pgTildeZ Qx Qy (v.1 - 1, v.2 - 1))) +
      (∑ q ∈ Finset.univ \ pgIntTorusVerts Lx Ly Qx Qy Sx Sy, (g : ℂ) • pgX q) := by
  simp [twoZDefectPartHam, signedPartHam]
private lemma pgAncZ_pair_eq {Lx Ly Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ pgPlaqSites Qx Qy Sx Sy)
    (hp₂ : p₂ ∈ pgPlaqSites Qx Qy Sx Sy) (hne : p₁ ≠ p₂) :
    pgAncZ (Lx := Lx) (Ly := Ly) Qx Qy (Sx := Sx) (Sy := Sy) p₁ * pgAncZ Qx Qy p₂ =
      pauliZProd (({p₁, p₂} : Finset (ℕ × ℕ)).image (pgAncIdx Qx Qy)) := by
  have hne' := fun h ↦ hne (pgAncIdx_injOn (Lx := Lx) (Ly := Ly) Qx Qy Sx Sy hp₁ hp₂ h)
  rw [Finset.image_insert, Finset.image_singleton, pauliZProd_insert_of_notMem _ _
    (by simp only [Finset.mem_singleton]; exact hne'), pauliZProd_singleton, pgAncZ_def, pgAncZ_def]
private lemma lambdaEtaRowD_eq_rect {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hj1 : Qy < j) (hj2 : j < Qy + Sy) :
    lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy =
      pauliXProd ((Finset.Ioc i Qx ×ˢ Finset.Ioc (j - 1) j).image (pgPhysW (Lx := Lx) (Ly := Ly)
          (Sx := Sx) (Sy := Sy))) *
        pauliZProd (({(Qx, j - 1), (Qx, j)} : Finset (ℕ × ℕ)).image (pgAncIdx Qx Qy)) := by
  have hrect : (Finset.Ioc i Qx ×ˢ Finset.Ioc (j - 1) j).image
      (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)) =
      (Finset.Ioc i Qx).image
        (fun k ↦ pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) (k, j)) := by
    ext idx; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ ↦ ⟨u, hu, by rw [← huv, show v = j by omega]⟩,
      fun ⟨k, hk, hkj⟩ ↦ ⟨(k, j), ⟨hk, by omega, le_rfl⟩, hkj⟩⟩
  rw [lambdaEtaRowD_def, hrect, mul_assoc, pgAncZ_pair_eq
    (mem_pgPlaq le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sx)) (by omega) (by omega))
    (mem_pgPlaq le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sx)) (by omega) hj2)
    (by simp [Prod.ext_iff]; omega)]
private lemma lambdaEtaColD_eq_rect {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi1 : Qx < i) (hi2 : i < Qx + Sx) :
    lambdaEtaColD Lx Ly i j Qx Qy Sx Sy =
      pauliXProd ((Finset.Ioc (i - 1) i ×ˢ Finset.Ioc j Qy).image (pgPhysW (Lx := Lx) (Ly := Ly)
          (Sx := Sx) (Sy := Sy))) *
        pauliZProd (({(i - 1, Qy), (i, Qy)} : Finset (ℕ × ℕ)).image (pgAncIdx Qx Qy)) := by
  have hrect : (Finset.Ioc (i - 1) i ×ˢ Finset.Ioc j Qy).image
      (pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy)) =
      (Finset.Ioc j Qy).image
        (fun k ↦ pgPhysW (Lx := Lx) (Ly := Ly) (Sx := Sx) (Sy := Sy) (i, k)) := by
    ext idx; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ ↦ ⟨v, hv, by rw [← huv, show u = i by omega]⟩,
      fun ⟨k, hk, hik⟩ ↦ ⟨(i, k), ⟨⟨by omega, le_rfl⟩, hk⟩, hik⟩⟩
  rw [lambdaEtaColD_def, hrect, mul_assoc, pgAncZ_pair_eq
    (mem_pgPlaq (by omega) (by omega) le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sy)))
    (mem_pgPlaq (by omega) hi2 le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sy)))
    (by simp [Prod.ext_iff]; omega)]
private lemma rectMembraneOp_eq_rect (Lx Ly i a j b Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (Qx Qy : ℕ) : rectMembraneOp Lx Ly i a j b Sx Sy =
    pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image (pgPhysW (Lx := Lx) (Ly := Ly)
      (Sx := Sx) (Sy := Sy))) * pauliZProd ((∅ : Finset (ℕ × ℕ)).image (pgAncIdx Qx Qy)) := by
  simp [rectMembraneOp_def]
private lemma rectMembraneFusedOp_eq_rect {Lx Ly i a j b Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi : Qx ≤ i) (hia : i < a) (ha : a < Qx + Sx)
    (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) : rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy =
    pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image (pgPhysW (Lx := Lx) (Ly := Ly)
      (Sx := Sx) (Sy := Sy))) *
      pauliZProd (({(i, b), (a, b)} : Finset _).image (pgAncIdx Qx Qy)) := by
  rw [rectMembraneFusedOp_def, rectMembraneOp_def, mul_assoc, pgAncZ_pair_eq
    (mem_pgPlaq hi (by omega) hb1 hb2) (mem_pgPlaq (by omega) ha hb1 hb2)
    (by simp [Prod.ext_iff]; omega)]
/-- Horizontal fusion operator `lambdaEtaRowD` squares to the identity. -/
theorem lambdaEtaRowD_mul_self {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hj1 : Qy < j) (hj2 : j < Qy + Sy) :
    lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy * lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy = 1 := by
  rw [lambdaEtaRowD_eq_rect hj1 hj2]; exact pauliWord_mul_self_of_disjoint (rectXProd_disjoint _ _)
/-- Horizontal fusion operator `lambdaEtaRowD` commutes with `partGaussOp`. -/
theorem lambdaEtaRowD_comm_partGaussOp {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hj1 : Qy < j) (hj2 : j < Qy + Sy) (v : ℕ × ℕ) :
    Commute (lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy) (partGaussOp Qx Qy v) := by
  rw [lambdaEtaRowD_eq_rect hj1 hj2]; exact commute_rectXProd_partGaussOp _ _ v
/-- Horizontal fusion operator `lambdaEtaRowD` commutes with `projPartGauss`. -/
theorem lambdaEtaRowD_comm_projPartGauss {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hj1 : Qy < j) (hj2 : j < Qy + Sy) :
    Commute (lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy) (projPartGauss Lx Ly Qx Qy Sx Sy) := by
  rw [lambdaEtaRowD_eq_rect hj1 hj2]; exact commute_rectXProd_projPartGauss _ _
/-- Horizontal defect fusion $\mathcal{D} \times \eta^{\mathrm{row}} = \mathcal{D}$
(Eq. `eq:Dxf` L1055, SM III.C L3795). -/
theorem conj_lambdaEtaRowD_etaRowDefectPartHam {Lx Ly i j Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    (hi : i < Qx) (hj1 : Qy < j) (hj2 : j < Qy + Sy) (g : ℝ) :
    lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy * etaRowDefectPartHam Lx Ly i j Qx Qy Sx Sy g *
        lambdaEtaRowD Lx Ly i j Qx Qy Sx Sy = partGaugedProjHam Lx Ly Qx Qy Sx Sy g := by
  rw [lambdaEtaRowD_eq_rect hj1 hj2]
  exact conj_rectXProd_pair hQx hQy hi (by omega) (by omega) (by omega)
    (i, j - 1) (i, j) (Qx, j - 1) (Qx, j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp [pgPlaqSites_def]; omega) (by simp [pgPlaqSites_def]; omega)
    (mem_pgPlaq le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sx)) (by omega) (by omega))
    (mem_pgPlaq le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sx)) (by omega) hj2)
    (fun a b ↦ by simp only [Prod.ext_iff]; omega) g
/-- Vertical fusion operator `lambdaEtaColD` squares to the identity. -/
theorem lambdaEtaColD_mul_self {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi1 : Qx < i) (hi2 : i < Qx + Sx) :
    lambdaEtaColD Lx Ly i j Qx Qy Sx Sy * lambdaEtaColD Lx Ly i j Qx Qy Sx Sy = 1 := by
  rw [lambdaEtaColD_eq_rect hi1 hi2]; exact pauliWord_mul_self_of_disjoint (rectXProd_disjoint _ _)
/-- Vertical fusion operator `lambdaEtaColD` commutes with `partGaussOp`. -/
theorem lambdaEtaColD_comm_partGaussOp {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi1 : Qx < i) (hi2 : i < Qx + Sx) (v : ℕ × ℕ) :
    Commute (lambdaEtaColD Lx Ly i j Qx Qy Sx Sy) (partGaussOp Qx Qy v) := by
  rw [lambdaEtaColD_eq_rect hi1 hi2]; exact commute_rectXProd_partGaussOp _ _ v
/-- Vertical fusion operator `lambdaEtaColD` commutes with `projPartGauss`. -/
theorem lambdaEtaColD_comm_projPartGauss {Lx Ly i j Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi1 : Qx < i) (hi2 : i < Qx + Sx) :
    Commute (lambdaEtaColD Lx Ly i j Qx Qy Sx Sy) (projPartGauss Lx Ly Qx Qy Sx Sy) := by
  rw [lambdaEtaColD_eq_rect hi1 hi2]; exact commute_rectXProd_projPartGauss _ _
/-- Vertical defect fusion $\mathcal{D} \times \eta^{\mathrm{col}} = \mathcal{D}$
(Eq. `eq:Dxf` L1056, SM III.C L3788). -/
theorem conj_lambdaEtaColD_etaColDefectPartHam {Lx Ly i j Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy]
    (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    (hj : j < Qy) (hi1 : Qx < i) (hi2 : i < Qx + Sx) (g : ℝ) :
    lambdaEtaColD Lx Ly i j Qx Qy Sx Sy * etaColDefectPartHam Lx Ly i j Qx Qy Sx Sy g *
        lambdaEtaColD Lx Ly i j Qx Qy Sx Sy = partGaugedProjHam Lx Ly Qx Qy Sx Sy g := by
  rw [lambdaEtaColD_eq_rect hi1 hi2]
  exact conj_rectXProd_pair hQx hQy (by omega) hj (by omega) (by omega)
    (i - 1, j) (i, j) (i - 1, Qy) (i, Qy) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp [pgPlaqSites_def]; omega) (by simp [pgPlaqSites_def]; omega)
    (mem_pgPlaq (by omega) (by omega) le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sy)))
    (mem_pgPlaq (by omega) hi2 le_rfl (Nat.lt_add_of_pos_right (NeZero.pos Sy)))
    (fun a b ↦ by simp only [Prod.ext_iff]; omega) g
/-- Rectangular membrane operator `rectMembraneOp` squares to the identity. -/
theorem rectMembraneOp_mul_self (Lx Ly i a j b Sx Sy : ℕ) [NeZero Lx] [NeZero Ly] :
    rectMembraneOp Lx Ly i a j b Sx Sy * rectMembraneOp Lx Ly i a j b Sx Sy = 1 := by
  simp [rectMembraneOp_def]
/-- Fused membrane operator `rectMembraneFusedOp` squares to the identity. -/
theorem rectMembraneFusedOp_mul_self {Lx Ly i a j b Qx Qy Sx Sy : ℕ} [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (hi : Qx ≤ i) (hia : i < a) (ha : a < Qx + Sx)
    (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) : rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy *
      rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy = 1 := by
  rw [rectMembraneFusedOp_eq_rect hi hia ha hb1 hb2]
  exact pauliWord_mul_self_of_disjoint (rectXProd_disjoint _ _)
/-- Bare membrane `rectMembraneOp` commutes with `partGaussOp`. -/
theorem rectMembraneOp_comm_partGaussOp (Lx Ly i a j b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] (v : ℕ × ℕ) :
    Commute (rectMembraneOp Lx Ly i a j b Sx Sy) (partGaussOp Qx Qy v) := by
  rw [rectMembraneOp_eq_rect Lx Ly i a j b Sx Sy Qx Qy]; exact commute_rectXProd_partGaussOp _ _ v
/-- Fused membrane `rectMembraneFusedOp` commutes with `partGaussOp`. -/
theorem rectMembraneFusedOp_comm_partGaussOp {Lx Ly i a j b Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] (hi : Qx ≤ i) (hia : i < a)
    (ha : a < Qx + Sx) (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) (v : ℕ × ℕ) :
    Commute (rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy) (partGaussOp Qx Qy v) := by
  rw [rectMembraneFusedOp_eq_rect hi hia ha hb1 hb2]; exact commute_rectXProd_partGaussOp _ _ v
/-- Bare membrane `rectMembraneOp` commutes with `projPartGauss`. -/
theorem rectMembraneOp_comm_projPartGauss (Lx Ly i a j b Qx Qy Sx Sy : ℕ) [NeZero Lx] [NeZero Ly]
    [NeZero Sx] [NeZero Sy] :
    Commute (rectMembraneOp Lx Ly i a j b Sx Sy) (projPartGauss Lx Ly Qx Qy Sx Sy) := by
  rw [rectMembraneOp_eq_rect Lx Ly i a j b Sx Sy Qx Qy]; exact commute_rectXProd_projPartGauss _ _
/-- Fused membrane `rectMembraneFusedOp` commutes with `projPartGauss`. -/
theorem rectMembraneFusedOp_comm_projPartGauss {Lx Ly i a j b Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] (hi : Qx ≤ i) (hia : i < a)
    (ha : a < Qx + Sx) (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) : Commute
      (rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy) (projPartGauss Lx Ly Qx Qy Sx Sy) := by
  rw [rectMembraneFusedOp_eq_rect hi hia ha hb1 hb2]; exact commute_rectXProd_projPartGauss _ _
/-- Bare rectangular membrane `rectMembraneOp` exchanges two exterior fractons for two interior
$\tilde Z$ defects (SM III.C L3639). -/
theorem conj_rectMembraneOp_twoFractonPartHam {Lx Ly i a j b Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    (hi : Qx ≤ i) (hia : i < a) (ha : a < Qx + Sx) (hj : j < Qy)
    (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) (g : ℝ) :
    rectMembraneOp Lx Ly i a j b Sx Sy * twoFractonPartHam Lx Ly i a j Qx Qy Sx Sy g *
        rectMembraneOp Lx Ly i a j b Sx Sy = twoZDefectPartHam Lx Ly i a b Qx Qy Sx Sy g := by
  rw [rectMembraneOp_eq_rect Lx Ly i a j b Sx Sy Qx Qy]
  refine conj_rectXProd_defect hQx hQy hia (by omega) (by omega) (by omega) ∅
    (Finset.empty_subset _) (i, j) (a, j) (i, b) (a, b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (mem_pgPlaq hi (by omega) hb1 hb2) (mem_pgPlaq (by omega) ha hb1 hb2)
    (fun u v ↦ by simp only [Prod.ext_iff]; omega) _ (fun p hp ↦ by
      simp only [pgPlaqSites_def, Finset.mem_product, Finset.mem_Ico] at hp
      simp only [Finset.notMem_empty, ↓reduceIte, Prod.ext_iff]
      split_ifs <;> first | rfl | omega) g
/-- Fracton-duality fusion $\mathcal{D} \times f = \mathcal{D}$ on the finite torus
(Eq. `eq:Dxf` L1055, SM III.C L3637). -/
theorem conj_rectMembraneFusedOp_twoFractonPartHam {Lx Ly i a j b Qx Qy Sx Sy : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Sx] [NeZero Sy] (hQx : Qx + Sx < Lx) (hQy : Qy + Sy < Ly)
    (hi : Qx ≤ i) (hia : i < a) (ha : a < Qx + Sx) (hj : j < Qy)
    (hb1 : Qy ≤ b) (hb2 : b < Qy + Sy) (g : ℝ) :
    rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy *
        twoFractonPartHam Lx Ly i a j Qx Qy Sx Sy g *
        rectMembraneFusedOp Lx Ly i a j b Qx Qy Sx Sy =
      partGaugedProjHam Lx Ly Qx Qy Sx Sy g := by
  rw [rectMembraneFusedOp_eq_rect hi hia ha hb1 hb2]
  exact conj_rectXProd_pair hQx hQy hia (by omega) (by omega) (by omega)
    (i, j) (a, j) (i, b) (a, b) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by simp [pgPlaqSites_def]; omega) (by simp [pgPlaqSites_def]; omega)
    (mem_pgPlaq hi (by omega) hb1 hb2) (mem_pgPlaq (by omega) ha hb1 hb2)
    (fun u v ↦ by simp only [Prod.ext_iff]; omega) g

end DefectFusionOperators

end SingleFractonAndDefectFusion

end Papers.arxiv_2512_21436
