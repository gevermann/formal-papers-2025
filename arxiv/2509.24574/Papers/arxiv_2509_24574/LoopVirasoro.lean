module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.LoopVirasoroProps
public import Papers.arxiv_2509_24574.Section3Main

/-!
# Universal Whittaker Modules over the Loop Virasoro Algebra (Section 5)

Formalization of **Remark 5.1**, **Corollary 5.4**, **Theorem 5.5**, and **Corollary 5.6**
(lines 1086–1212) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

under standard Lean axioms:

1. `whittakerSpace_LGe_le_span_of_two_mul_not_mem`, `whittakerSpace_LGe_eq_span_of_two_mul_not_mem`,
   `whittakerSpace_LGe_le_span_of_not_mem_two_mul_sub_one`, and
   `whittakerSpace_LGe_eq_span_of_not_mem_two_mul_sub_one` (**Corollary 5.4**, `.tex:1197`):
   $W(\mathfrak{L}_{\ge N}, \phi)_\phi = \mathbb{C} v_\phi$ when $\phi_{2N} \notin \mathcal{E}$ or
   $\phi_{2N-1} \notin \mathcal{E}$.
2. `isIrreducible_universalWhittakerModule_LGe_iff`,
   `isSimpleModule_universalWhittakerModule_LGe_iff` (**Theorem 5.5**, `.tex:1202`), and their
   involution transfers
   `isIrreducible_universalWhittakerModule_LLeNeg_iff` and
   `isSimpleModule_universalWhittakerModule_LLeNeg_iff` (**Remark 5.1**, `.tex:1086`).
3. `prod_virDPoly_mem_whittakerSpace_LGe` (**Corollary 5.6**, `.tex:1207`): explicit Whittaker
   vectors $\prod_{j=1}^s \mathrm{D}(N-1, f_j) v_\phi$ for
   $f_j \in \mathrm{Ann}(\phi_{2N-1}) \cap \mathrm{Ann}(\phi_{2N})$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentPolynomial

/-! ### 1. Witt-to-Virasoro Transfer, Corollary 5.4, and Corollary 5.6 -/

section
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma uea_ι_mul_sub_mul_ι_vir {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
      UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
end

theorem loopWittToVirasoro_mem_LGe (N : ℕ) {x : LoopWitt} (hx : x ∈ gGe N) :
    loopWittToVirasoro x ∈ LGe N := by
  have hx' : x ∈ Submodule.span ℂ
      {z : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), (N : ℤ) ≤ n ∧ z = D n hn k} := hx
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact (LGe N).add_mem ih₁ ih₂)
    (fun c _ _ ih ↦ by rw [map_smul]; exact (LGe N).smul_mem c ih) hx'
  rintro _ ⟨n, hn, k, hnN, rfl⟩; rw [loopWittToVirasoro_apply]; exact virDLoop_mem_LGe hnN k

/-- The canonical Lie subalgebra inclusion `gGe N →ₗ⁅ℂ⁆ LGe N` induced by `loopWittToVirasoro`. -/
@[expose] noncomputable def wittGeIncl (N : ℕ) : gGe N →ₗ⁅ℂ⁆ LGe N where
  toLinearMap :=
    { toFun := fun x ↦ ⟨loopWittToVirasoro x.1, loopWittToVirasoro_mem_LGe N x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add loopWittToVirasoro _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul loopWittToVirasoro _ _) }
  map_lie' := fun {_ _} ↦ Subtype.ext (loopWittToVirasoro.map_lie _ _)

@[simp] theorem coe_wittGeIncl (N : ℕ) (x : gGe N) :
    (wittGeIncl N x : LoopVirasoro) = loopWittToVirasoro (x : LoopWitt) := rfl

/-- Restriction of a Whittaker function `φ` on `LGe N` along `wittGeIncl N` to `gGe N`. -/
@[expose] noncomputable def restrictWhittakerFun (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    WhittakerFunction (gGe N) :=
  WhittakerFunction.mkOfLinear
    { toFun := fun x ↦ φ.apply (wittGeIncl N x)
      map_add' := fun x y ↦ by rw [map_add, φ.apply_add]
      map_smul' := fun c x ↦ by rw [map_smul, φ.apply_smul, RingHom.id_apply, smul_eq_mul] }
    fun x y ↦ by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LieHom.map_lie, φ.apply_lie]

@[simp] theorem restrictWhittakerFun_apply (N : ℕ) (φ : WhittakerFunction (LGe N)) (x : gGe N) :
    (restrictWhittakerFun N φ).apply x = φ.apply (wittGeIncl N x) := rfl

theorem gGeModeFun_restrictWhittakerFun (N : ℕ) (φ : WhittakerFunction (LGe N))
    (n : ℤ) (hn : (N : ℤ) ≤ n) :
    gGeModeFun N (restrictWhittakerFun N φ) n hn = LGeModeFun N φ n hn := by
  refine laurent_dual_ext fun r ↦ ?_; rw [gGeModeFun_T, LGeModeFun_T, restrictWhittakerFun_apply]
  congr 1; exact Subtype.ext (loopWittToVirasoro_apply n (by omega) r)

private noncomputable def whittakerMapOfLieHom {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ →ₗ⁅ℂ⁆ L₂)
    {a₁ : LieSubalgebra ℂ L₁} {a₂ : LieSubalgebra ℂ L₂} (ha : ∀ x : a₁, e x.1 ∈ a₂)
    (φ₁ : WhittakerFunction a₁) (φ₂ : WhittakerFunction a₂)
    (hφ : ∀ x : a₁, φ₁.apply x = φ₂.apply ⟨e x.1, ha x⟩) :
    UniversalWhittakerModule a₁ φ₁ →ₗ[ℂ] UniversalWhittakerModule a₂ φ₂ :=
  let F₀ : UniversalEnvelopingAlgebra ℂ L₁ →ₗ[ℂ] UniversalWhittakerModule a₂ φ₂ :=
    ((whittakerLeftIdeal a₂ φ₂).restrictScalars ℂ).mkQ.comp
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ e).toLinearMap
  have hF₀ : ∀ u, F₀ u = Submodule.Quotient.mk (TauCeti.UniversalEnvelopingAlgebra.map ℂ e u) :=
    fun _ ↦ rfl
  (whittakerLeftIdeal a₁ φ₁).restrictScalars ℂ |>.liftQ F₀ fun w hw ↦ by
    rw [LinearMap.mem_ker]
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨x, rfl⟩
      rw [map_sub, hF₀, hF₀, TauCeti.UniversalEnvelopingAlgebra.map_ι, AlgHom.commutes, hφ x]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span ⟨⟨e x.1, ha x⟩, rfl⟩)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul r _ _ ih =>
      rw [hF₀, Submodule.Quotient.mk_eq_zero] at ih ⊢
      change TauCeti.UniversalEnvelopingAlgebra.map ℂ e (r * _) ∈ _
      rw [map_mul]; exact (whittakerLeftIdeal a₂ φ₂).smul_mem _ ih

private lemma whittakerMapOfLieHom_mk {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ →ₗ⁅ℂ⁆ L₂)
    {a₁ : LieSubalgebra ℂ L₁} {a₂ : LieSubalgebra ℂ L₂} (ha : ∀ x : a₁, e x.1 ∈ a₂)
    (φ₁ : WhittakerFunction a₁) (φ₂ : WhittakerFunction a₂)
    (hφ : ∀ x : a₁, φ₁.apply x = φ₂.apply ⟨e x.1, ha x⟩) (u : UniversalEnvelopingAlgebra ℂ L₁) :
    whittakerMapOfLieHom e ha φ₁ φ₂ hφ (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (TauCeti.UniversalEnvelopingAlgebra.map ℂ e u) := rfl

private lemma whittakerMapOfLieHom_lie {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ →ₗ⁅ℂ⁆ L₂)
    {a₁ : LieSubalgebra ℂ L₁} {a₂ : LieSubalgebra ℂ L₂} (ha : ∀ x : a₁, e x.1 ∈ a₂)
    (φ₁ : WhittakerFunction a₁) (φ₂ : WhittakerFunction a₂)
    (hφ : ∀ x : a₁, φ₁.apply x = φ₂.apply ⟨e x.1, ha x⟩)
    (z : L₁) (m : UniversalWhittakerModule a₁ φ₁) :
    whittakerMapOfLieHom e ha φ₁ φ₂ hφ ⁅z, m⁆ =
      ⁅e z, whittakerMapOfLieHom e ha φ₁ φ₂ hφ m⁆ := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  conv_lhs =>
    rw [← smul_whittakerGen, TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket,
      ← mul_smul, smul_whittakerGen, whittakerMapOfLieHom_mk, map_mul,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, ← smul_whittakerGen, mul_smul,
      ← TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, smul_whittakerGen]
  rw [whittakerMapOfLieHom_mk]

/-- Canonical `ℂ`-linear embedding $W(\mathfrak{g}_{\ge N}, \phi|_{\mathfrak{g}_{\ge N}}) \to
W(\mathfrak{L}_{\ge N}, \phi)$ intertwining the $\mathfrak{g}$-action via
`loopWittToVirasoro`. -/
noncomputable def wittToVirWhittakerMap (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    UniversalWhittakerModule (gGe N) (restrictWhittakerFun N φ) →ₗ[ℂ]
      UniversalWhittakerModule (LGe N) φ :=
  whittakerMapOfLieHom loopWittToVirasoro (fun x ↦ loopWittToVirasoro_mem_LGe N x.2)
    (restrictWhittakerFun N φ) φ (fun _ ↦ rfl)

theorem wittToVirWhittakerMap_smul (N : ℕ) (φ : WhittakerFunction (LGe N))
    (u : UniversalEnvelopingAlgebra ℂ LoopWitt) :
    wittToVirWhittakerMap N φ (u • whittakerGen (gGe N) (restrictWhittakerFun N φ)) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ loopWittToVirasoro u • whittakerGen (LGe N) φ := by
  rw [smul_whittakerGen, smul_whittakerGen]; rfl

@[simp] theorem wittToVirWhittakerMap_whittakerGen (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    wittToVirWhittakerMap N φ (whittakerGen (gGe N) (restrictWhittakerFun N φ)) =
      whittakerGen (LGe N) φ := by
  simpa using wittToVirWhittakerMap_smul N φ 1

theorem wittToVirWhittakerMap_lie (N : ℕ) (φ : WhittakerFunction (LGe N))
    (z : LoopWitt) (m : UniversalWhittakerModule (gGe N) (restrictWhittakerFun N φ)) :
    wittToVirWhittakerMap N φ ⁅z, m⁆ =
      ⁅loopWittToVirasoro z, wittToVirWhittakerMap N φ m⁆ :=
  whittakerMapOfLieHom_lie loopWittToVirasoro (fun x ↦ loopWittToVirasoro_mem_LGe N x.2)
    (restrictWhittakerFun N φ) φ (fun _ ↦ rfl) z m

/-- Degree-preserving injection `PBWMode (LtDeg N) → PBWMode (LtIntDeg N)` sending `r` to `r`. -/
@[expose] def wittToVirModeEmbed (N : ℕ) (p : PBWMode (LtDeg N)) : PBWMode (LtIntDeg N) :=
  ⟨⟨p.deg.1, p.deg.2.2⟩, p.mode⟩

private lemma wittToVirModeEmbed_strictMono (N : ℕ) : StrictMono (wittToVirModeEmbed N) := by
  rintro ⟨⟨r₁, h₁⟩, m₁⟩ ⟨⟨r₂, h₂⟩, m₂⟩ hlt
  rcases hlt with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · have h1' : r₁ = r₂ := congrArg Subtype.val h1
    exact Or.inr ⟨Subtype.ext h1', h2⟩

private lemma pbwMonomial_map_loopWitt {N : ℕ} (u : List (PBWMode (LtDeg N))) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ loopWittToVirasoro
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u) =
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
        (u.map (wittToVirModeEmbed N)) := by
  induction u with
  | nil => simp [pbwMonomial_nil]
  | cons x xs ih =>
    simp only [pbwMonomial_cons, List.map_cons, map_mul,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, ih]
    congr 2; rw [coe_gLtBasis, loopWittToVirasoro_apply, coe_LGeComplBasis]; rfl

theorem wittToVirWhittakerMap_gGePBWBasis (N : ℕ) (φ : WhittakerFunction (LGe N))
    (α : PBWMode (LtDeg N) →₀ ℕ) :
    wittToVirWhittakerMap N φ (gGePBWBasis N (restrictWhittakerFun N φ) α) =
      LGePBWBasis N φ (α.mapDomain (wittToVirModeEmbed N)) := by
  classical
  rw [gGePBWBasis_apply, wittToVirWhittakerMap_smul, pbwMonomial_map_loopWitt]
  refine pbwMonomial_sorted_eq_LGePBWBasis φ ?_ |>.trans ?_
  · exact (Multiset.pairwise_sort _ _).map (wittToVirModeEmbed N)
      (fun _ _ hab ↦ (wittToVirModeEmbed_strictMono N).monotone hab)
  · congr 1; ext q
    simp only [Multiset.toFinsupp_apply, Multiset.coe_count]
    by_cases hq : ∃ p : PBWMode (LtDeg N), wittToVirModeEmbed N p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [Finsupp.mapDomain_apply_of_injective (wittToVirModeEmbed_strictMono N).injective]
      change (List.map (wittToVirModeEmbed N) (α.toMultiset.sort (· ≤ ·))).count
        (wittToVirModeEmbed N p) = _
      rw [List.count_map_of_injective _ _ (wittToVirModeEmbed_strictMono N).injective,
        ← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    · push Not at hq
      have h0 : α.mapDomain (wittToVirModeEmbed N) q = 0 := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        exact Finset.sum_eq_zero fun p _ ↦ by
          dsimp only; rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hq p))]
      rw [h0, List.count_eq_zero.mpr fun hmem ↦ by
        obtain ⟨p, -, hp⟩ := List.mem_map.mp hmem; exact hq p hp]

theorem wittToVirWhittakerMap_injective (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    Function.Injective (wittToVirWhittakerMap N φ) := by
  classical
  rw [injective_iff_map_eq_zero]; intro u hu
  have hrepr :
      (∑ α ∈ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u).support,
        ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u α) •
          gGePBWBasis N (restrictWhittakerFun N φ) α) = u := by
    conv_rhs =>
      rw [← (gGePBWBasis N (restrictWhittakerFun N φ)).linearCombination_repr u,
        Finsupp.linearCombination_apply]
    rfl
  have hu' : ∑ α ∈ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u).support,
      ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u α) •
        LGePBWBasis N φ (α.mapDomain (wittToVirModeEmbed N)) = 0 := by
    calc _ = ∑ α ∈ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u).support,
          wittToVirWhittakerMap N φ
            (((gGePBWBasis N (restrictWhittakerFun N φ)).repr u α) •
              gGePBWBasis N (restrictWhittakerFun N φ) α) :=
          Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, wittToVirWhittakerMap_gGePBWBasis]
      _ = wittToVirWhittakerMap N φ
            (∑ α ∈ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u).support,
              ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u α) •
                gGePBWBasis N (restrictWhittakerFun N φ) α) := (map_sum _ _ _).symm
      _ = wittToVirWhittakerMap N φ u := congrArg (wittToVirWhittakerMap N φ) hrepr
      _ = 0 := hu
  apply (gGePBWBasis N (restrictWhittakerFun N φ)).repr.injective; ext α
  rw [map_zero, Finsupp.zero_apply]
  by_cases hα : α ∈ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u).support
  · exact linearIndependent_iff'.mp ((LGePBWBasis N φ).linearIndependent.comp
      (Finsupp.mapDomain (wittToVirModeEmbed N))
      (Finsupp.mapDomain_injective (wittToVirModeEmbed_strictMono N).injective))
      _ ((gGePBWBasis N (restrictWhittakerFun N φ)).repr u) hu' α hα
  · exact Finsupp.notMem_support_iff.mp hα

private lemma whittakerSpace_LGe_subset_range_wittToVir {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) {v : UniversalWhittakerModule (LGe N) φ}
    (hv : v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ)) :
    ∃ u ∈ whittakerSpace (gGe N) (restrictWhittakerFun N φ)
        (UniversalWhittakerModule (gGe N) (restrictWhittakerFun N φ)),
      wittToVirWhittakerMap N φ u = v := by
  classical
  let pull (β : PBWMode (LtIntDeg N) →₀ ℕ) : PBWMode (LtDeg N) →₀ ℕ :=
    β.comapDomain (wittToVirModeEmbed N) (wittToVirModeEmbed_strictMono N).injective.injOn
  have hpull_map : ∀ β ∈ ((LGePBWBasis N φ).repr v).support,
      (pull β).mapDomain (wittToVirModeEmbed N) = β := fun β hβ ↦
    Finsupp.mapDomain_comapDomain (wittToVirModeEmbed N)
      (wittToVirModeEmbed_strictMono N).injective β fun q hqs ↦ by
      have hlt : q.deg.1 < (N : ℤ) := q.deg.2
      have hge0 : 0 ≤ q.deg.1 := by
        by_contra hneg; push Not at hneg
        have hpos : 0 < lthAt β q.deg := by
          simp only [lthAt_def, Finsupp.sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨q, hqs, by simp [Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hqs)]⟩
        have h0 := lthAt_neg_eq_zero_of_mem_whittakerSpace_LGe hN φ hv hβ q.deg.1 hlt hneg
        change lthAt β q.deg = 0 at h0; omega
      exact ⟨⟨⟨q.deg.1, by omega, hlt⟩, q.mode⟩, rfl⟩
  let u : UniversalWhittakerModule (gGe N) (restrictWhittakerFun N φ) :=
    ∑ β ∈ ((LGePBWBasis N φ).repr v).support,
      ((LGePBWBasis N φ).repr v β) • gGePBWBasis N (restrictWhittakerFun N φ) (pull β)
  have huv : wittToVirWhittakerMap N φ u = v := by
    rw [map_sum]; conv_rhs => rw [basis_repr_sum_LGe φ v]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [map_smul, wittToVirWhittakerMap_gGePBWBasis, hpull_map β hβ]
  refine ⟨u, fun x ↦ ?_, huv⟩
  apply wittToVirWhittakerMap_injective N φ
  rw [wittToVirWhittakerMap_lie, huv, map_smul, huv]
  have h := hv (wittGeIncl N x); rwa [coe_wittGeIncl] at h

/-- **Corollary 5.4(1)** (inclusion form): if $\phi_{2N} \notin \mathcal{E}$, then
$W(\mathfrak{L}_{\ge N}, \phi)_\phi \le \mathbb{C} v_\phi$. -/
theorem whittakerSpace_LGe_le_span_of_two_mul_not_mem {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (h2N : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) ≤
      Submodule.span ℂ ({whittakerGen (LGe N) φ} :
        Set (UniversalWhittakerModule (LGe N) φ)) := by
  intro v hv
  obtain ⟨u, hu_whit, rfl⟩ := whittakerSpace_LGe_subset_range_wittToVir hN φ hv
  have h2N' : gGeModeFun N (restrictWhittakerFun N φ) (2 * (N : ℤ)) (by omega) ∉
      expPolySubmodule := by rwa [gGeModeFun_restrictWhittakerFun]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (whittakerSpace_le_span_of_two_mul_not_mem hN (restrictWhittakerFun N φ) h2N' hu_whit)
  rw [map_smul, wittToVirWhittakerMap_whittakerGen]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- **Corollary 5.4(1)**: if $\phi_{2N} \notin \mathcal{E}$, then
$W(\mathfrak{L}_{\ge N}, \phi)_\phi = \mathbb{C} v_\phi$. -/
theorem whittakerSpace_LGe_eq_span_of_two_mul_not_mem {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (h2N : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) =
      Submodule.span ℂ ({whittakerGen (LGe N) φ} :
        Set (UniversalWhittakerModule (LGe N) φ)) :=
  le_antisymm (whittakerSpace_LGe_le_span_of_two_mul_not_mem hN φ h2N)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

/-- **Corollary 5.4(2)** (inclusion form): if $\phi_{2N} \in \mathcal{E}$ and
$\phi_{2N-1} \notin \mathcal{E}$, then
$W(\mathfrak{L}_{\ge N}, \phi)_\phi \le \mathbb{C} v_\phi$. -/
theorem whittakerSpace_LGe_le_span_of_not_mem_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (h2N : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule)
    (h2N1 : LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) ≤
      Submodule.span ℂ ({whittakerGen (LGe N) φ} :
        Set (UniversalWhittakerModule (LGe N) φ)) := by
  intro v hv
  obtain ⟨u, hu_whit, rfl⟩ := whittakerSpace_LGe_subset_range_wittToVir hN φ hv
  have h2N' : gGeModeFun N (restrictWhittakerFun N φ) (2 * (N : ℤ)) (by omega) ∈
      expPolySubmodule := by rwa [gGeModeFun_restrictWhittakerFun]
  have h2N1' : gGeModeFun N (restrictWhittakerFun N φ) (2 * (N : ℤ) - 1) (by omega) ∉
      expPolySubmodule := by rwa [gGeModeFun_restrictWhittakerFun]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (whittakerSpace_le_span_of_not_mem_two_mul_sub_one hN (restrictWhittakerFun N φ)
      h2N' h2N1' hu_whit)
  rw [map_smul, wittToVirWhittakerMap_whittakerGen]
  exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

/-- **Corollary 5.4(2)**: if $\phi_{2N} \in \mathcal{E}$ and $\phi_{2N-1} \notin \mathcal{E}$,
then $W(\mathfrak{L}_{\ge N}, \phi)_\phi = \mathbb{C} v_\phi$. -/
theorem whittakerSpace_LGe_eq_span_of_not_mem_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (h2N : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule)
    (h2N1 : LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) =
      Submodule.span ℂ ({whittakerGen (LGe N) φ} :
        Set (UniversalWhittakerModule (LGe N) φ)) :=
  le_antisymm (whittakerSpace_LGe_le_span_of_not_mem_two_mul_sub_one hN φ h2N h2N1)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

/-- **Corollary 5.6**: let $\phi_{2N-1}, \phi_{2N} \in \mathcal{E}$. For any
$f_1, \dots, f_s \in \mathrm{Ann}(\phi_{2N-1}) \cap \mathrm{Ann}(\phi_{2N})$, we have
$\prod_{j=1}^s \mathrm{D}(N-1, f_j) v_\phi \in W(\mathfrak{L}_{\ge N}, \phi)_\phi$. -/
theorem prod_virDPoly_mem_whittakerSpace_LGe {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) (fs : List (LaurentPolynomial ℂ))
    (hfs : ∀ f ∈ fs,
      f ∈ laurentAnn (LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega)) ∧
      f ∈ laurentAnn (LGeModeFun N φ (2 * (N : ℤ)) (by omega))) :
    ((fs.map fun f ↦ UniversalEnvelopingAlgebra.ι ℂ (virDPoly ((N : ℤ) - 1) f)).prod) •
      whittakerGen (LGe N) φ ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) := by
  have hfs' : ∀ f ∈ fs,
      f ∈ laurentAnn (gGeModeFun N (restrictWhittakerFun N φ) (2 * (N : ℤ) - 1) (by omega)) ∧
      f ∈ laurentAnn (gGeModeFun N (restrictWhittakerFun N φ) (2 * (N : ℤ)) (by omega)) :=
    fun f hf ↦ by
      rw [gGeModeFun_restrictWhittakerFun, gGeModeFun_restrictWhittakerFun]; exact hfs f hf
  have hu_whit := prod_DPoly_mem_whittakerSpace_gGe hN (restrictWhittakerFun N φ) fs hfs'
  let u := ((fs.map fun f ↦
    UniversalEnvelopingAlgebra.ι ℂ (DPoly ((N : ℤ) - 1) (by omega) f)).prod) •
      whittakerGen (gGe N) (restrictWhittakerFun N φ)
  have hmap_prod : ∀ gs : List (LaurentPolynomial ℂ),
      TauCeti.UniversalEnvelopingAlgebra.map ℂ loopWittToVirasoro
        ((gs.map fun f ↦
          UniversalEnvelopingAlgebra.ι ℂ (DPoly ((N : ℤ) - 1) (by omega) f)).prod) =
      (gs.map fun f ↦ UniversalEnvelopingAlgebra.ι ℂ (virDPoly ((N : ℤ) - 1) f)).prod :=
    fun gs ↦ by
    induction gs with
    | nil => simp
    | cons f rest ih =>
      rw [List.map_cons, List.prod_cons, map_mul, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        loopWittToVirasoro_DPoly, List.map_cons, List.prod_cons, ih]
  have hmap_eq : wittToVirWhittakerMap N φ u =
      ((fs.map fun f ↦ UniversalEnvelopingAlgebra.ι ℂ (virDPoly ((N : ℤ) - 1) f)).prod) •
        whittakerGen (LGe N) φ := by rw [wittToVirWhittakerMap_smul, hmap_prod]
  rw [← hmap_eq]
  refine LGe_whittaker_induction φ (wittToVirWhittakerMap N φ u) fun i hiN k ↦ ?_
  have hact := hu_whit ⟨D i (by omega) k, D_mem_gGe (by omega) hiN k⟩
  have h1 := congrArg (wittToVirWhittakerMap N φ) hact
  rw [wittToVirWhittakerMap_lie, (wittToVirWhittakerMap N φ).map_smul] at h1
  change ⁅loopWittToVirasoro (D i (by omega) k), wittToVirWhittakerMap N φ u⁆ =
    (restrictWhittakerFun N φ).apply ⟨D i (by omega) k, D_mem_gGe (by omega) hiN k⟩ •
      wittToVirWhittakerMap N φ u at h1
  rwa [loopWittToVirasoro_apply, restrictWhittakerFun_apply,
    show wittGeIncl N ⟨D i (by omega) k, D_mem_gGe (by omega) hiN k⟩ =
      ⟨virDLoop i k, virDLoop_mem_LGe hiN k⟩ from
      Subtype.ext (loopWittToVirasoro_apply i (by omega) k)] at h1

/-! ### 2. Theorem 5.5 and Remark 5.1 Transfer -/

private noncomputable def degWeight (N : ℕ) (p : PBWMode (LtIntDeg N)) : ℕ :=
  ((N : ℤ) - p.deg.1).toNat

private lemma one_le_degWeight (N : ℕ) (p : PBWMode (LtIntDeg N)) : 1 ≤ degWeight N p := by
  have := p.deg.2; dsimp only [degWeight]; omega

private noncomputable def virRank (N : ℕ) (α : PBWMode (LtIntDeg N) →₀ ℕ) : ℕ :=
  α.sum fun p n ↦ n * degWeight N p

private noncomputable def wordRank (N : ℕ) (u : List (PBWMode (LtIntDeg N))) : ℕ :=
  (u.map (degWeight N)).sum

private lemma wordRank_cons (N : ℕ) (x : PBWMode (LtIntDeg N)) (xs : List (PBWMode (LtIntDeg N))) :
    wordRank N (x :: xs) = degWeight N x + wordRank N xs := rfl

private lemma virRank_toFinsupp_coe (N : ℕ) (u : List (PBWMode (LtIntDeg N))) :
    virRank N (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) = wordRank N u := by
  classical
  induction u with
  | nil => simp [virRank, wordRank]
  | cons x xs ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    have hadd : ∀ α β : PBWMode (LtIntDeg N) →₀ ℕ,
        virRank N (α + β) = virRank N α + virRank N β := fun α β ↦ by
      simp only [virRank]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    have hsing : virRank N (Finsupp.single x 1) = degWeight N x := by
      simp [virRank, Finsupp.sum_single_index]
    rw [hadd, hsing, ih, wordRank_cons]

private lemma wordRank_sort (N : ℕ) (α : PBWMode (LtIntDeg N) →₀ ℕ) :
    wordRank N (α.toMultiset.sort (· ≤ ·)) = virRank N α := by
  rw [← virRank_toFinsupp_coe, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

private noncomputable def virRankSpanLt (N : ℕ) (φ : WhittakerFunction (LGe N)) (R : ℕ) :
    Submodule ℂ (UniversalWhittakerModule (LGe N) φ) :=
  Submodule.span ℂ {v | ∃ β : PBWMode (LtIntDeg N) →₀ ℕ,
    virRank N β < R ∧ v = LGePBWBasis N φ β}

private lemma virRankSpanLt_mono (N : ℕ) (φ : WhittakerFunction (LGe N)) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) : virRankSpanLt N φ R₁ ≤ virRankSpanLt N φ R₂ :=
  Submodule.span_mono fun _ ⟨β, hβ, h⟩ ↦ ⟨β, lt_of_lt_of_le hβ hR, h⟩

private noncomputable def insertVirMode {N : ℕ} (x : PBWMode (LtIntDeg N)) :
    List (PBWMode (LtIntDeg N)) → List (PBWMode (LtIntDeg N))
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertVirMode x ys

private lemma perm_insertVirMode {N : ℕ} (x : PBWMode (LtIntDeg N)) :
    ∀ ys : List (PBWMode (LtIntDeg N)), (insertVirMode x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insertVirMode]; split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertVirMode x ys).cons y).trans (List.Perm.swap x y ys)

private lemma mem_insertVirMode {N : ℕ} (x z : PBWMode (LtIntDeg N)) :
    ∀ ys, z ∈ insertVirMode x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertVirMode]
  | y :: ys => by
    dsimp [insertVirMode]; split_ifs <;> [simp; simp [mem_insertVirMode x z ys, or_left_comm]]

private lemma pairwise_insertVirMode {N : ℕ} (x : PBWMode (LtIntDeg N)) :
    ∀ {ys : List (PBWMode (LtIntDeg N))},
      ys.Pairwise (· ≤ ·) → (insertVirMode x ys).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
    dsimp [insertVirMode]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hp).1 z hzs), hp⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_,
        pairwise_insertVirMode x (List.pairwise_cons.mp hp).2⟩
      rcases (mem_insertVirMode x z ys).mp hz with rfl | hzs
      · exact le_of_lt (lt_of_not_ge hxy)
      · exact (List.pairwise_cons.mp hp).1 z hzs

private lemma virRank_mul_span {N R S : ℕ} (φ : WhittakerFunction (LGe N))
    (hB : ∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ R →
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
        whittakerGen (LGe N) φ -
        LGePBWBasis N φ (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) ∈
        virRankSpanLt N φ (wordRank N u))
    (y : PBWMode (LtIntDeg N)) {v : UniversalWhittakerModule (LGe N) φ}
    (hbound : degWeight N y + S ≤ R + 1) (hv : v ∈ virRankSpanLt N φ S) :
    UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N y : LoopVirasoro) • v ∈
      virRankSpanLt N φ (degWeight N y + S) := by
  refine Submodule.span_induction (p := fun w _ ↦
      UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N y : LoopVirasoro) • w ∈
        virRankSpanLt N φ (degWeight N y + S)) ?_ (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
    (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hv₁) hv
  rintro _ ⟨β, hβ, rfl⟩
  let u_β := y :: β.toMultiset.sort (· ≤ ·)
  have hwr : wordRank N u_β = degWeight N y + virRank N β := by
    rw [wordRank_cons, wordRank_sort]
  have hprod : UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N y : LoopVirasoro) •
      LGePBWBasis N φ β =
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u_β •
        whittakerGen (LGe N) φ := by
    rw [LGePBWBasis_apply, ← mul_smul, ← pbwMonomial_cons ℂ LoopVirasoro
      (fun i ↦ (LGeComplBasis N i : LoopVirasoro))]
  rw [hprod, ← sub_add_cancel (pbwMonomial _ _ _ u_β • whittakerGen (LGe N) φ)
    (LGePBWBasis N φ _)]
  exact Submodule.add_mem _ (virRankSpanLt_mono N φ (by omega) (hB u_β (by omega)))
    (Submodule.subset_span ⟨_, by rw [virRank_toFinsupp_coe, hwr]; omega, rfl⟩)

private lemma virRank_br_act {N R B : ℕ} (φ : WhittakerFunction (LGe N))
    (hA : ∀ (u : List (PBWMode (LtIntDeg N))) (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ),
      wordRank N u ≤ R → LGeShiftedOp N φ m hmN k •
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
          whittakerGen (LGe N) φ) ∈ virRankSpanLt N φ (wordRank N u))
    (hB : ∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ R →
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
        whittakerGen (LGe N) φ -
        LGePBWBasis N φ (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) ∈
        virRankSpanLt N φ (wordRank N u))
    (d l : ℤ) (y : PBWMode (LtIntDeg N)) (ys : List (PBWMode (LtIntDeg N)))
    (hBlt : wordRank N ys < B) (hR : wordRank N ys ≤ R)
    (hdeg : d + y.deg.1 < (N : ℤ) →
      ((N : ℤ) - (d + y.deg.1)).toNat + wordRank N ys < B ∧
        ((N : ℤ) - (d + y.deg.1)).toNat + wordRank N ys ≤ R) :
    UniversalEnvelopingAlgebra.ι ℂ ⁅virDLoop d l, virDLoop y.deg.1 y.mode⁆ •
      (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) ys •
        whittakerGen (LGe N) φ) ∈ virRankSpanLt N φ B := by
  have hpbw : ∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ R →
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
        whittakerGen (LGe N) φ ∈ virRankSpanLt N φ (wordRank N u + 1) := fun u hu ↦ by
    rw [← sub_add_cancel (pbwMonomial _ _ _ u • whittakerGen (LGe N) φ) (LGePBWBasis N φ _)]
    exact Submodule.add_mem _ (virRankSpanLt_mono N φ (by omega) (hB u hu))
      (Submodule.subset_span ⟨_, by rw [virRank_toFinsupp_coe]; omega, rfl⟩)
  rw [lie_virDLoop, map_add (UniversalEnvelopingAlgebra.ι ℂ),
    map_smul (UniversalEnvelopingAlgebra.ι ℂ), map_smul (UniversalEnvelopingAlgebra.ι ℂ),
    add_smul, smul_assoc, smul_assoc]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · by_cases hltN : d + y.deg.1 < (N : ℤ)
    · let y' : PBWMode (LtIntDeg N) := ⟨⟨d + y.deg.1, hltN⟩, l + y.mode⟩
      have hy'_eq : virDLoop (d + y.deg.1) (l + y.mode) =
          (LGeComplBasis N y' : LoopVirasoro) := (coe_LGeComplBasis N y').symm
      have hrk : wordRank N (y' :: ys) = ((N : ℤ) - (d + y.deg.1)).toNat + wordRank N ys := rfl
      obtain ⟨hb1, hb2⟩ := hdeg hltN
      rw [hy'_eq, ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ _),
        ← pbwMonomial_cons ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) y' ys]
      exact virRankSpanLt_mono N φ (by omega) (hpbw (y' :: ys) (hrk ▸ hb2))
    · have hgeN : (N : ℤ) ≤ d + y.deg.1 := not_lt.mp hltN
      let c_sc : ℂ := LGeModeFun N φ (d + y.deg.1) hgeN (LaurentPolynomial.T (l + y.mode))
      have hsplit : UniversalEnvelopingAlgebra.ι ℂ (virDLoop (d + y.deg.1) (l + y.mode)) =
          LGeShiftedOp N φ (d + y.deg.1) hgeN (l + y.mode) +
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopVirasoro) c_sc :=
        (sub_add_cancel _ _).symm
      rw [hsplit, add_smul, algebraMap_smul]
      exact Submodule.add_mem _
        (virRankSpanLt_mono N φ (le_of_lt hBlt) (hA ys (d + y.deg.1) hgeN (l + y.mode) hR))
        (Submodule.smul_mem _ c_sc (virRankSpanLt_mono N φ hBlt (hpbw ys hR)))
  · rw [virCLoop_smul_eq]
    exact Submodule.smul_mem _ _ (virRankSpanLt_mono N φ hBlt (hpbw ys hR))

private lemma virRank_insert_diff {N R : ℕ} (hN : 1 ≤ N) (φ : WhittakerFunction (LGe N))
    (hA : ∀ (u : List (PBWMode (LtIntDeg N))) (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ),
      wordRank N u ≤ R → LGeShiftedOp N φ m hmN k •
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
          whittakerGen (LGe N) φ) ∈ virRankSpanLt N φ (wordRank N u))
    (hB : ∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ R →
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
        whittakerGen (LGe N) φ -
        LGePBWBasis N φ (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) ∈
        virRankSpanLt N φ (wordRank N u))
    (x : PBWMode (LtIntDeg N)) (xs : List (PBWMode (LtIntDeg N))) :
    xs.Pairwise (· ≤ ·) → wordRank N (x :: xs) ≤ R + 1 →
    pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: xs) •
      whittakerGen (LGe N) φ -
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
        (insertVirMode x xs) • whittakerGen (LGe N) φ ∈
      virRankSpanLt N φ (wordRank N (x :: xs)) := by
  induction xs generalizing x with
  | nil => intro _ _; simp [insertVirMode]
  | cons y ys ihxs =>
    intro hp hu; dsimp only [insertVirMode]; split_ifs with hxy
    · rw [sub_self]; exact Submodule.zero_mem _
    · have hx1 := one_le_degWeight N x; have hy1 := one_le_degWeight N y
      have hswap : pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
            (x :: y :: ys) • whittakerGen (LGe N) φ -
          pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
            (y :: x :: ys) • whittakerGen (LGe N) φ ∈
          virRankSpanLt N φ (wordRank N (x :: y :: ys)) := by
        have hbr := uea_ι_mul_sub_mul_ι_vir (LGeComplBasis N x : LoopVirasoro)
          (LGeComplBasis N y : LoopVirasoro)
        simp only [pbwMonomial_cons]
        rw [← sub_smul, ← mul_assoc, ← mul_assoc, ← sub_mul, hbr, mul_smul,
          coe_LGeComplBasis, coe_LGeComplBasis]
        rw [wordRank_cons, wordRank_cons] at hu ⊢
        exact virRank_br_act φ hA hB x.deg.1 x.mode y ys (by omega) (by omega) fun _ ↦ by
          have := x.deg.2; have := y.deg.2; dsimp only [degWeight] at hu ⊢; omega
      have htail := ihxs x (List.pairwise_cons.mp hp).2 (by
        rw [wordRank_cons, wordRank_cons] at hu; rw [wordRank_cons]; omega)
      have hstep : pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
            (y :: x :: ys) • whittakerGen (LGe N) φ -
          pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
            (y :: insertVirMode x ys) • whittakerGen (LGe N) φ ∈
          virRankSpanLt N φ (wordRank N (x :: y :: ys)) := by
        have hS : wordRank N (x :: ys) = degWeight N x + wordRank N ys := wordRank_cons N x ys
        have hbound : degWeight N y + wordRank N (x :: ys) ≤ R + 1 := by
          rw [wordRank_cons, wordRank_cons] at hu; omega
        rw [pbwMonomial_cons ℂ LoopVirasoro _ y (x :: ys),
          pbwMonomial_cons ℂ LoopVirasoro _ y (insertVirMode x ys),
          mul_smul (UniversalEnvelopingAlgebra.ι ℂ _),
          mul_smul (UniversalEnvelopingAlgebra.ι ℂ _), ← smul_sub,
          show wordRank N (x :: y :: ys) = degWeight N y + wordRank N (x :: ys) by
            rw [wordRank_cons, wordRank_cons, wordRank_cons]; omega]
        exact virRank_mul_span φ hB y hbound htail
      rw [← sub_add_sub_cancel
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: y :: ys) •
          whittakerGen (LGe N) φ)
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (y :: x :: ys) •
          whittakerGen (LGe N) φ)]
      exact Submodule.add_mem _ hswap hstep

private lemma virRank_shifted_and_sort {N : ℕ} (hN : 1 ≤ N) (φ : WhittakerFunction (LGe N)) :
    ∀ R : ℕ,
      (∀ (u : List (PBWMode (LtIntDeg N))) (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ),
        wordRank N u ≤ R →
        LGeShiftedOp N φ m hmN k •
          (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
            whittakerGen (LGe N) φ) ∈ virRankSpanLt N φ (wordRank N u)) ∧
      (∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ R →
        pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
          whittakerGen (LGe N) φ -
          LGePBWBasis N φ (Multiset.toFinsupp (u : Multiset (PBWMode (LtIntDeg N)))) ∈
          virRankSpanLt N φ (wordRank N u)) := by
  intro R; induction R with
  | zero =>
    have hnil : ∀ u : List (PBWMode (LtIntDeg N)), wordRank N u ≤ 0 → u = [] := fun u hu ↦ by
      cases u with
      | nil => rfl
      | cons x _ => have := one_le_degWeight N x; rw [wordRank_cons] at hu; omega
    refine ⟨fun u m hmN k hu ↦ ?_, fun u hu ↦ ?_⟩
    · obtain rfl := hnil u hu
      rw [pbwMonomial_nil, one_smul, LGeShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
    · obtain rfl := hnil u hu
      rw [pbwMonomial_nil, one_smul, Multiset.coe_nil, map_zero, LGePBWBasis_zero, sub_self]
      exact Submodule.zero_mem _
  | succ R ih =>
    have hA : ∀ (u : List (PBWMode (LtIntDeg N))) (m : ℤ) (hmN : (N : ℤ) ≤ m) (k : ℤ),
        wordRank N u ≤ R + 1 →
        LGeShiftedOp N φ m hmN k •
          (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) u •
            whittakerGen (LGe N) φ) ∈ virRankSpanLt N φ (wordRank N u) := by
      intro u m hmN k hu; cases u with
      | nil =>
        rw [pbwMonomial_nil, one_smul, LGeShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
      | cons y ys =>
        have hy1 := one_le_degWeight N y
        have hys_rk : wordRank N ys < wordRank N (y :: ys) := by rw [wordRank_cons]; omega
        have hys_le : wordRank N ys ≤ R := by rw [wordRank_cons] at hu; omega
        rw [pbwMonomial_cons, ← mul_smul]
        have hcomm := uea_ι_mul_sub_mul_ι_vir (virDLoop m k) (LGeComplBasis N y : LoopVirasoro)
        have hL : LGeShiftedOp N φ m hmN k *
            UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N y : LoopVirasoro) =
            UniversalEnvelopingAlgebra.ι ℂ (LGeComplBasis N y : LoopVirasoro) *
              LGeShiftedOp N φ m hmN k +
            UniversalEnvelopingAlgebra.ι ℂ
              ⁅virDLoop m k, (LGeComplBasis N y : LoopVirasoro)⁆ := by
          rw [LGeShiftedOp_def, sub_mul, mul_sub, Algebra.commutes, ← hcomm]; abel
        have hbr_eq : ⁅virDLoop m k, (LGeComplBasis N y : LoopVirasoro)⁆ =
            ⁅virDLoop m k, virDLoop y.deg.1 y.mode⁆ := by rw [coe_LGeComplBasis]
        rw [← mul_assoc, hL, add_mul, add_smul, mul_assoc, mul_smul, mul_smul, mul_smul, hbr_eq]
        refine Submodule.add_mem _
          (by
            rw [wordRank_cons]
            exact virRank_mul_span φ ih.2 y
              (by rw [wordRank_cons] at hu; omega) (ih.1 ys m hmN k hys_le))
          (virRank_br_act φ ih.1 ih.2 m k y ys hys_rk hys_le fun _ ↦ by
            have := y.deg.2; rw [wordRank_cons] at hu ⊢; dsimp only [degWeight] at hu ⊢; omega)
    refine ⟨hA, fun u hu ↦ ?_⟩; cases u with
    | nil =>
      rw [pbwMonomial_nil, one_smul, Multiset.coe_nil, map_zero, LGePBWBasis_zero, sub_self]
      exact Submodule.zero_mem _
    | cons x xs =>
      have hx1 := one_le_degWeight N x
      let β := Multiset.toFinsupp (xs : Multiset (PBWMode (LtIntDeg N)))
      let w_β := β.toMultiset.sort (· ≤ ·)
      have h1 : pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: xs) •
            whittakerGen (LGe N) φ -
          pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: w_β) •
            whittakerGen (LGe N) φ ∈ virRankSpanLt N φ (wordRank N (x :: xs)) := by
        rw [pbwMonomial_cons ℂ LoopVirasoro _ x xs, pbwMonomial_cons ℂ LoopVirasoro _ x w_β,
          mul_smul, mul_smul, ← smul_sub, ← LGePBWBasis_apply, wordRank_cons]
        exact virRank_mul_span φ ih.2 x (by rw [wordRank_cons] at hu; omega)
          (ih.2 xs (by rw [wordRank_cons] at hu; omega))
      have hwr_eq : wordRank N (x :: w_β) = wordRank N (x :: xs) := by
        rw [wordRank_cons, wordRank_cons, wordRank_sort, virRank_toFinsupp_coe]
      have h2 := hwr_eq ▸ virRank_insert_diff hN φ ih.1 ih.2 x w_β (Multiset.pairwise_sort _ _)
        (hwr_eq ▸ hu)
      have h3 : pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
          (insertVirMode x w_β) • whittakerGen (LGe N) φ =
          LGePBWBasis N φ (Multiset.toFinsupp ((x :: xs : List _) : Multiset _)) := by
        refine pbwMonomial_sorted_eq_LGePBWBasis φ
          (pairwise_insertVirMode x (Multiset.pairwise_sort _ _)) |>.trans ?_
        congr 1; apply congrArg Multiset.toFinsupp
        have hperm1 : ((insertVirMode x w_β : List (PBWMode (LtIntDeg N))) :
            Multiset (PBWMode (LtIntDeg N))) =
            x ::ₘ (w_β : Multiset (PBWMode (LtIntDeg N))) :=
          Multiset.coe_eq_coe.mpr (perm_insertVirMode x w_β)
        have hsort_ms : (w_β : Multiset (PBWMode (LtIntDeg N))) = β.toMultiset :=
          Multiset.sort_eq β.toMultiset (· ≤ ·)
        rw [hperm1, hsort_ms]
        dsimp only [β]
        rw [Multiset.toFinsupp_toMultiset, Multiset.cons_coe]
      rw [← h3, ← sub_add_sub_cancel
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: xs) •
          whittakerGen (LGe N) φ)
        (pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro)) (x :: w_β) •
          whittakerGen (LGe N) φ)]
      exact Submodule.add_mem _ h1 h2

private lemma exists_nonzero_mem_whittakerSpace_LGe {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N))
    (M : LieSubmodule ℂ LoopVirasoro (UniversalWhittakerModule (LGe N) φ)) (hM : M ≠ ⊥) :
    ∃ v ∈ M, v ≠ 0 ∧ v ∈ whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) := by
  classical
  let maxVR (v : UniversalWhittakerModule (LGe N) φ) : ℕ :=
    ((LGePBWBasis N φ).repr v).support.sup (virRank N)
  let P (r : ℕ) : Prop := ∃ v ∈ M, v ≠ 0 ∧ maxVR v = r
  have hex : ∃ r, P r := by
    obtain ⟨v₀, hv₀M, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ hM (LieSubmodule.toSubmodule_injective h))
    exact ⟨maxVR v₀, v₀, hv₀M, hv₀0, rfl⟩
  let r_min := Nat.find hex
  obtain ⟨v, hvM, hv0, hvr⟩ := Nat.find_spec hex
  change maxVR v = r_min at hvr
  refine ⟨v, hvM, hv0, LGe_whittaker_of_shifted_eq_zero φ v fun m hmN k ↦ ?_⟩
  by_contra hv'_ne
  let v' := LGeShiftedOp N φ m hmN k • v
  have hv'M : v' ∈ M := by
    dsimp only [v']; rw [LGeShiftedOp_def, sub_smul, LGeModeFun_T,
      ← TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, algebraMap_smul]
    exact M.sub_mem (M.lie_mem hvM) (M.smul_mem _ hvM)
  have hv'_mem : v' ∈ virRankSpanLt N φ r_min := by
    dsimp only [v']; conv_rhs => rw [basis_repr_sum_LGe φ v]
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [smul_comm]; refine Submodule.smul_mem _ _ ?_
    have hα_rk : virRank N α ≤ r_min := by
      rw [← hvr]; exact Finset.le_sup (f := virRank N) hα
    have hmem := (virRank_shifted_and_sort hN φ (virRank N α)).1 (α.toMultiset.sort (· ≤ ·))
      m hmN k (by rw [wordRank_sort])
    rw [← LGePBWBasis_apply, wordRank_sort] at hmem
    exact virRankSpanLt_mono N φ hα_rk hmem
  have hv'_lt : maxVR v' < r_min := by
    rcases eq_or_ne r_min 0 with hr0 | hr_pos
    · exfalso; rw [hr0] at hv'_mem
      have hbot : virRankSpanLt N φ 0 = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)
      rw [hbot, Submodule.mem_bot] at hv'_mem; exact hv'_ne hv'_mem
    · refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hr_pos)).mpr fun β hβ ↦ ?_
      exact mem_support_repr_span_LGe φ hv'_mem hβ
  exact Nat.find_min hex hv'_lt ⟨v', hv'M, hv'_ne, rfl⟩

/-- **Theorem 5.5 (Lie irreducibility)**: for $N \ge 1$ and any
Whittaker function $\phi : \mathfrak{L}_{\ge N} \to \mathbb{C}$, the universal Whittaker
$\mathfrak{L}$-module $W(\mathfrak{L}_{\ge N}, \phi)$ is irreducible if and only if
$\phi_{2N-1} \notin \mathcal{E}$ or $\phi_{2N} \notin \mathcal{E}$. -/
theorem isIrreducible_universalWhittakerModule_LGe_iff {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) :
    LieModule.IsIrreducible ℂ LoopVirasoro (UniversalWhittakerModule (LGe N) φ) ↔
      LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule ∨
        LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule := by
  refine ⟨fun hirr ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact isReducible_LGe_of_mem_expPolySubmodule hN φ hnot.1 hnot.2 hirr
  · have hwhit_le : whittakerSpace (LGe N) φ (UniversalWhittakerModule (LGe N) φ) ≤
        Submodule.span ℂ ({whittakerGen (LGe N) φ} : Set _) := by
      rcases hor with h2N1 | h2N
      · by_cases h2N_mem : LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule
        · exact whittakerSpace_LGe_le_span_of_not_mem_two_mul_sub_one hN φ h2N_mem h2N1
        · exact whittakerSpace_LGe_le_span_of_two_mul_not_mem hN φ h2N_mem
      · exact whittakerSpace_LGe_le_span_of_two_mul_not_mem hN φ h2N
    have : Nontrivial (UniversalWhittakerModule (LGe N) φ) :=
      ⟨⟨whittakerGen (LGe N) φ, 0, whittakerGen_LGe_ne_zero N φ⟩⟩
    refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
    obtain ⟨v, hvM, hv0, hvφ⟩ := exists_nonzero_mem_whittakerSpace_LGe hN φ M hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hwhit_le hvφ)
    have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
    have hwM : whittakerGen (LGe N) φ ∈ M := by simpa [inv_smul_smul₀ hc0] using M.smul_mem c⁻¹ hvM
    rw [eq_top_iff, ← lieSpan_whittakerGen_eq_top (LGe N) φ]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hwM)

/-- **Theorem 5.5 (module simplicity)**: for $N \ge 1$ and any
Whittaker function $\phi : \mathfrak{L}_{\ge N} \to \mathbb{C}$, the universal Whittaker
$\mathfrak{L}$-module $W(\mathfrak{L}_{\ge N}, \phi)$ is simple over $U(\mathfrak{L})$ if and
only if $\phi_{2N-1} \notin \mathcal{E}$ or $\phi_{2N} \notin \mathcal{E}$. -/
theorem isSimpleModule_universalWhittakerModule_LGe_iff {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) :
    IsSimpleModule (UniversalEnvelopingAlgebra ℂ LoopVirasoro)
        (UniversalWhittakerModule (LGe N) φ) ↔
      LGeModeFun N φ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule ∨
        LGeModeFun N φ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule := by
  rw [← TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule (fun z m ↦
    (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket ℂ LoopVirasoro _ z m).symm)]
  exact isIrreducible_universalWhittakerModule_LGe_iff hN φ

private lemma isIrreducible_of_twisted_linearEquiv {L V₁ V₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V₁] [Module ℂ V₁] [LieRingModule L V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [LieRingModule L V₂]
    (e : L ≃ₗ⁅ℂ⁆ L) (f : V₁ ≃ₗ[ℂ] V₂) (hlie : ∀ (z : L) (v : V₁), f ⁅z, v⁆ = ⁅e z, f v⁆)
    (h₂ : LieModule.IsIrreducible ℂ L V₂) : LieModule.IsIrreducible ℂ L V₁ := by
  have hV₂ : Nontrivial V₂ := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : LieSubmodule ℂ L V₂) ≠ ⊤) (Subsingleton.elim _ _)
  have : Nontrivial V₁ := f.symm.injective.nontrivial
  refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
  let M' : LieSubmodule ℂ L V₂ :=
    { toSubmodule := M.toSubmodule.map f.toLinearMap
      lie_mem := by
        rintro z _ ⟨v, hv, rfl⟩
        refine ⟨⁅e.symm z, v⁆, M.lie_mem hv, ?_⟩
        change f ⁅e.symm z, v⁆ = ⁅z, f v⁆; rw [hlie, e.apply_symm_apply] }
  have hM'_ne : M' ≠ ⊥ := fun hbot ↦ hM (LieSubmodule.toSubmodule_injective (eq_bot_iff.mpr
    fun v hv ↦ by
      have hv' : f v ∈ (M' : Submodule ℂ V₂) := ⟨v, hv, rfl⟩
      rw [hbot] at hv'; change f v ∈ (⊥ : Submodule ℂ V₂) at hv'
      exact (Submodule.mem_bot ℂ).mpr
        (f.injective (by rw [(Submodule.mem_bot ℂ).mp hv', map_zero]))))
  have hM'_top := (h₂.eq_bot_or_eq_top M').resolve_left hM'_ne
  rw [eq_top_iff]; intro v _
  have hv' : f v ∈ (M' : Submodule ℂ V₂) := by rw [hM'_top]; trivial
  obtain ⟨w, hw, hfw⟩ := hv'
  rwa [← f.injective hfw]

private lemma uea_map_comp_eq_id {L : Type*} [LieRing L] [LieAlgebra ℂ L] (e₁ e₂ : L →ₗ⁅ℂ⁆ L)
    (h : ∀ x : L, e₁ (e₂ x) = x) (u : UniversalEnvelopingAlgebra ℂ L) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ e₁
      (TauCeti.UniversalEnvelopingAlgebra.map ℂ e₂ u) = u := by
  induction u using induction_ι with
  | algebraMap c => simp
  | ι z =>
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι, h]
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul u₁ u₂ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂]

private noncomputable def pullWhittakerFun {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {a₁ a₂ : LieSubalgebra ℂ L} (ha : ∀ x : L, x ∈ a₁ ↔ e x ∈ a₂)
    (φ₂ : WhittakerFunction a₂) : WhittakerFunction a₁ :=
  WhittakerFunction.mkOfLinear
    { toFun := fun x ↦ φ₂.apply ⟨e x.1, (ha x.1).mp x.2⟩
      map_add' := fun x y ↦ by
        have h : (⟨e (x + y).1, (ha (x + y).1).mp (x + y).2⟩ : a₂) =
            ⟨e x.1, (ha x.1).mp x.2⟩ + ⟨e y.1, (ha y.1).mp y.2⟩ :=
          Subtype.ext (map_add e x.1 y.1)
        rw [h, φ₂.apply_add]
      map_smul' := fun c x ↦ by
        have h : (⟨e (c • x).1, (ha (c • x).1).mp (c • x).2⟩ : a₂) =
            c • ⟨e x.1, (ha x.1).mp x.2⟩ :=
          Subtype.ext (map_smul e c x.1)
        rw [h, φ₂.apply_smul, RingHom.id_apply, smul_eq_mul] }
    fun x y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h : (⟨e ⁅x, y⁆.1, (ha ⁅x, y⁆.1).mp ⁅x, y⁆.2⟩ : a₂) =
          ⁅(⟨e x.1, (ha x.1).mp x.2⟩ : a₂), ⟨e y.1, (ha y.1).mp y.2⟩⁆ :=
        Subtype.ext (e.map_lie x.1 y.1)
      rw [h, φ₂.apply_lie]

private lemma pullWhittakerFun_apply {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {a₁ a₂ : LieSubalgebra ℂ L} (ha : ∀ x : L, x ∈ a₁ ↔ e x ∈ a₂)
    (φ₂ : WhittakerFunction a₂) (x : a₁) :
    (pullWhittakerFun e ha φ₂).apply x = φ₂.apply ⟨e x.1, (ha x.1).mp x.2⟩ := rfl

private noncomputable def universalWhittakerModule_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {a₁ a₂ : LieSubalgebra ℂ L} (ha : ∀ x : L, x ∈ a₁ ↔ e x ∈ a₂)
    (φ₂ : WhittakerFunction a₂) :
    UniversalWhittakerModule a₁ (pullWhittakerFun e ha φ₂) ≃ₗ[ℂ]
      UniversalWhittakerModule a₂ φ₂ :=
  let φ₁ := pullWhittakerFun e ha φ₂
  let ha' : ∀ x : a₁, (e.toLieHom x.1) ∈ a₂ := fun x ↦ (ha x.1).mp x.2
  let hb' : ∀ y : a₂, (e.symm.toLieHom y.1) ∈ a₁ := fun y ↦
    (ha (e.symm y.1)).mpr (by simp)
  let hφ₁ : ∀ x : a₁, φ₁.apply x = φ₂.apply ⟨e.toLieHom x.1, ha' x⟩ :=
    pullWhittakerFun_apply e ha φ₂
  let hφ₂ : ∀ y : a₂, φ₂.apply y = φ₁.apply ⟨e.symm.toLieHom y.1, hb' y⟩ := fun y ↦ by
    rw [pullWhittakerFun_apply]; congr 1; exact Subtype.ext (e.apply_symm_apply y.1).symm
  LinearEquiv.ofLinearMap
    (whittakerMapOfLieHom e.toLieHom ha' φ₁ φ₂ hφ₁)
    (whittakerMapOfLieHom e.symm.toLieHom hb' φ₂ φ₁ hφ₂)
    (by
      apply LinearMap.ext; intro m; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      change Submodule.Quotient.mk (TauCeti.UniversalEnvelopingAlgebra.map ℂ e.toLieHom
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ e.symm.toLieHom u)) = Submodule.Quotient.mk u
      rw [uea_map_comp_eq_id _ _ (fun x ↦ e.apply_symm_apply x)])
    (by
      apply LinearMap.ext; intro m; obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      change Submodule.Quotient.mk (TauCeti.UniversalEnvelopingAlgebra.map ℂ e.symm.toLieHom
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ e.toLieHom u)) = Submodule.Quotient.mk u
      rw [uea_map_comp_eq_id _ _ (fun x ↦ e.symm_apply_apply x)])

private lemma universalWhittakerModule_lieEquiv_lie {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {a₁ a₂ : LieSubalgebra ℂ L} (ha : ∀ x : L, x ∈ a₁ ↔ e x ∈ a₂)
    (φ₂ : WhittakerFunction a₂) (z : L)
    (m : UniversalWhittakerModule a₁ (pullWhittakerFun e ha φ₂)) :
    universalWhittakerModule_lieEquiv e ha φ₂ ⁅z, m⁆ =
      ⁅e z, universalWhittakerModule_lieEquiv e ha φ₂ m⁆ :=
  whittakerMapOfLieHom_lie e.toLieHom (fun x ↦ (ha x.1).mp x.2)
    (pullWhittakerFun e ha φ₂) φ₂ (pullWhittakerFun_apply e ha φ₂) z m

/-- **Remark 5.1**: for $N \ge 1$ and any Whittaker function
$\phi : \mathfrak{L}_{\le -N} \to \mathbb{C}$, the universal Whittaker $\mathfrak{L}$-module
$W(\mathfrak{L}_{\le -N}, \phi)$ is irreducible if and only if
$\phi_{1-2N} \notin \mathcal{E}$ or $\phi_{-2N} \notin \mathcal{E}$. -/
theorem isIrreducible_universalWhittakerModule_LLeNeg_iff {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LLeNeg N)) :
    LieModule.IsIrreducible ℂ LoopVirasoro (UniversalWhittakerModule (LLeNeg N) φ) ↔
      LLeNegModeFun N φ (-(2 * (N : ℤ) - 1)) (by omega) ∉ expPolySubmodule ∨
        LLeNegModeFun N φ (-(2 * (N : ℤ))) (by omega) ∉ expPolySubmodule := by
  let φ' := pullWhittakerFun loopVirInvolution (mem_LGe_iff_loopVirInvolution_mem_LLeNeg N) φ
  let f := universalWhittakerModule_lieEquiv loopVirInvolution
    (mem_LGe_iff_loopVirInvolution_mem_LLeNeg N) φ
  have hlie_f : ∀ (z : LoopVirasoro) (m : UniversalWhittakerModule (LGe N) φ'),
      f ⁅z, m⁆ = ⁅loopVirInvolution z, f m⁆ :=
    universalWhittakerModule_lieEquiv_lie loopVirInvolution
      (mem_LGe_iff_loopVirInvolution_mem_LLeNeg N) φ
  have hlie_finv : ∀ (z : LoopVirasoro) (m : UniversalWhittakerModule (LLeNeg N) φ),
      f.symm ⁅z, m⁆ = ⁅loopVirInvolution.symm z, f.symm m⁆ := fun z m ↦ by
    apply f.injective
    rw [f.apply_symm_apply, hlie_f, f.apply_symm_apply, loopVirInvolution.apply_symm_apply]
  have hirr_equiv : LieModule.IsIrreducible ℂ LoopVirasoro (UniversalWhittakerModule (LLeNeg N) φ) ↔
      LieModule.IsIrreducible ℂ LoopVirasoro (UniversalWhittakerModule (LGe N) φ') :=
    ⟨fun h ↦ isIrreducible_of_twisted_linearEquiv loopVirInvolution f hlie_f h,
     fun h ↦ isIrreducible_of_twisted_linearEquiv loopVirInvolution.symm f.symm hlie_finv h⟩
  have hmode_neg : ∀ (n : ℤ) (hn : (N : ℤ) ≤ n),
      LGeModeFun N φ' n hn = -LLeNegModeFun N φ (-n) (by omega) := fun n hn ↦ by
    refine laurent_dual_ext fun r ↦ ?_; rw [LGeModeFun_T, LinearMap.neg_apply, LLeNegModeFun_T]
    rw [pullWhittakerFun_apply, ← φ.apply_neg]; congr 1
    exact Subtype.ext (loopVirInvolution_virDLoop n r)
  rw [hirr_equiv, isIrreducible_universalWhittakerModule_LGe_iff hN φ',
    hmode_neg (2 * (N : ℤ) - 1) (by omega), hmode_neg (2 * (N : ℤ)) (by omega),
    Submodule.neg_mem_iff, Submodule.neg_mem_iff]

/-- **Remark 5.1 (module simplicity)**: for $N \ge 1$ and any Whittaker function
$\phi : \mathfrak{L}_{\le -N} \to \mathbb{C}$, the universal Whittaker $\mathfrak{L}$-module
$W(\mathfrak{L}_{\le -N}, \phi)$ is simple over $U(\mathfrak{L})$ if and only if
$\phi_{1-2N} \notin \mathcal{E}$ or $\phi_{-2N} \notin \mathcal{E}$. -/
theorem isSimpleModule_universalWhittakerModule_LLeNeg_iff {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LLeNeg N)) :
    IsSimpleModule (UniversalEnvelopingAlgebra ℂ LoopVirasoro)
        (UniversalWhittakerModule (LLeNeg N) φ) ↔
      LLeNegModeFun N φ (-(2 * (N : ℤ) - 1)) (by omega) ∉ expPolySubmodule ∨
        LLeNegModeFun N φ (-(2 * (N : ℤ))) (by omega) ∉ expPolySubmodule := by
  rw [← TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule (fun z m ↦
    (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket ℂ LoopVirasoro _ z m).symm)]
  exact isIrreducible_universalWhittakerModule_LLeNeg_iff hN φ

end Papers.arxiv_2509_24574
