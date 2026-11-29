/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Johannes Hölzl
-/
module

public import Mathlib.MeasureTheory.Integral.UpperLebesgue.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Convergence and algebra of lower and upper Lebesgue integrals

We prove monotone convergence and Fatou's lemma for upper integrals without measurability
assumptions, and develop addition, multiplication by constants, and trimming for both integrals.
Shared results are generated with `to_dual`; results with different hypotheses or inequalities
are stated separately. The lower convergence and approximation results used to construct the
upper integral are in `Lebesgue/MonotoneConvergence.lean`.
-/

public section

namespace MeasureTheory

open Set Filter ENNReal NNReal SimpleFunc
open scoped Topology

variable {α β : Type*} {m : MeasurableSpace α} {μ : Measure α}

local infixr:25 " →ₛ " => SimpleFunc

section MonotoneConvergence

/-- **Monotone convergence theorem** for upper Lebesgue integrals. -/
theorem uintegral_iSup {f : ℕ → α → ℝ≥0∞} (h_mono : Monotone f) :
    ∫⁺ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁺ a, f n a ∂μ := by
  refine le_antisymm ?_ (iSup_uintegral_le _)
  choose g hg hfg heq using fun n ↦ exists_measurable_ge_uintegral_eq_lintegral μ (f n)
  let G n a := ⨅ i ≥ n, g i a
  have h_mono' : Monotone G := fun n k hnk a ↦ biInf_mono fun i ↦ hnk.trans
  calc
    ∫⁺ a, ⨆ n, f n a ∂μ ≤ ∫⁻ a, ⨆ n, G n a ∂μ :=
      uintegral_le_lintegral (by fun_prop) fun a ↦ iSup_mono fun n ↦
        le_iInf₂ fun i hni ↦ (h_mono hni a).trans (hfg i a)
    _ = ⨆ n, ∫⁻ a, G n a ∂μ := lintegral_iSup (by fun_prop) h_mono'
    _ ≤ ⨆ n, ∫⁺ a, f n a ∂μ := iSup_mono fun n ↦ by
      grw [lintegral_mono fun a ↦ iInf₂_le n le_rfl, ← heq n]

-- The upper theorem needs no measurability assumption; the translation uses this stronger result.
to_dual_for lintegral_iSup := uintegral_iSup h_mono

/-- **Monotone convergence theorem** for an almost everywhere monotone sequence. -/
theorem uintegral_iSup' {f : ℕ → α → ℝ≥0∞}
    (h_mono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x) :
    ∫⁺ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁺ a, f n a ∂μ := by
  have hG : Monotone fun n a ↦ ⨆ i ≤ n, f i a :=
    fun n k hnk a ↦ biSup_mono fun i hi ↦ hi.trans hnk
  have heq (n) : (fun a ↦ ⨆ i ≤ n, f i a) =ᵐ[μ] f n := by
    filter_upwards [h_mono] with a ha using biSup_le_eq_of_monotone ha n
  simp [← uintegral_congr_ae (heq _), ← uintegral_iSup hG, biSup_le_eq_iSup]

/-- **Monotone convergence theorem** expressed with limits. -/
theorem uintegral_tendsto_of_tendsto_of_monotone {f : ℕ → α → ℝ≥0∞} {F : α → ℝ≥0∞}
    (h_mono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n ↦ ∫⁺ x, f n x ∂μ) atTop (𝓝 (∫⁺ x, F x ∂μ)) := by
  have hF : (fun x ↦ ⨆ n, f n x) =ᵐ[μ] F := by
    filter_upwards [h_mono, h_tendsto] with x hx hFx using iSup_eq_of_tendsto hx hFx
  rw [← uintegral_congr_ae hF, uintegral_iSup' h_mono]
  exact tendsto_atTop_iSup fun i j hij ↦
    uintegral_mono_ae (h_mono.mono fun x hx ↦ hx hij)

/-- **Monotone convergence theorem** with almost everywhere inequalities
between successive terms. -/
theorem uintegral_iSup_ae {f : ℕ → α → ℝ≥0∞}
    (h_mono : ∀ n, f n ≤ᵐ[μ] f (n + 1)) :
    ∫⁺ a, ⨆ n, f n a ∂μ = ⨆ n, ∫⁺ a, f n a ∂μ := by
  apply uintegral_iSup'
  filter_upwards [ae_all_iff.2 h_mono] with x hx using monotone_nat_of_le_succ hx

/-- **Monotone convergence theorem** for a countable family directed
by the almost everywhere order. -/
theorem uintegral_iSup_directed_ae [Countable β] {f : β → α → ℝ≥0∞}
    (h_directed : Directed (fun f g ↦ f ≤ᵐ[μ] g) f) :
    ∫⁺ a, ⨆ b, f b a ∂μ = ⨆ b, ∫⁺ a, f b a ∂μ := by
  cases isEmpty_or_nonempty β
  · simp
  obtain ⟨e, he⟩ := exists_surjective_nat β
  refine le_antisymm ?_ (iSup_uintegral_le _)
  calc
    ∫⁺ a, ⨆ b, f b a ∂μ = ∫⁺ a, ⨆ n, ⨆ i ≤ n, f (e i) a ∂μ := by
      simp_rw [biSup_le_eq_iSup, ← iSup_apply, he.iSup_comp]
    _ = ⨆ n, ∫⁺ a, ⨆ i ≤ n, f (e i) a ∂μ :=
      uintegral_iSup (fun n k hnk a ↦ biSup_mono fun i hi ↦ hi.trans hnk)
    _ ≤ ⨆ b, ∫⁺ a, f b a ∂μ := by
      refine iSup_le fun n ↦ ?_
      obtain ⟨k, hk⟩ := (h_directed.comp_of_surjective he).finset_le (Finset.Iic n)
      refine le_iSup_of_le (e k) (uintegral_mono_ae ?_)
      simpa [EventuallyLE, iSup_le_iff, ae_all_iff] using hk

/-- **Monotone convergence theorem** for a countable directed family. -/
theorem uintegral_iSup_directed [Countable β] {f : β → α → ℝ≥0∞}
    (h_directed : Directed (· ≤ ·) f) :
    ∫⁺ a, ⨆ b, f b a ∂μ = ⨆ b, ∫⁺ a, f b a ∂μ :=
  uintegral_iSup_directed_ae (h_directed.mono fun _ _ h ↦ .of_forall h)

to_dual_for lintegral_iSup_directed := uintegral_iSup_directed h_directed

/-- **Fatou's lemma** for upper Lebesgue integrals along a countably generated filter. -/
theorem uintegral_liminf_le {ι : Type*} {f : ι → α → ℝ≥0∞} {u : Filter ι}
    [IsCountablyGenerated u] :
    ∫⁺ a, liminf (fun i ↦ f i a) u ∂μ ≤ liminf (fun i ↦ ∫⁺ a, f i a ∂μ) u := by
  obtain ⟨s, hs⟩ := u.exists_antitone_basis
  simp only [hs.toHasBasis.liminf_eq_iSup_iInf, iSup_true]
  rw [uintegral_iSup]
  · exact iSup_mono fun n ↦ le_iInf₂_uintegral (fun i (_ : i ∈ s n) ↦ f i)
  · exact fun n k hnk a ↦ biInf_mono (hs.antitone hnk)

end MonotoneConvergence

section Add

theorem exists_measurable_superset_setUIntegral_eq {f : α → ℝ≥0∞} (s : Set α) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ ∫⁺ a in t, f a ∂μ = ∫⁺ a in s, f a ∂μ := by
  obtain ⟨g, hg, hfg, heq⟩ := exists_measurable_ge_uintegral_eq_lintegral (μ.restrict s) f
  obtain ⟨t, hst, ht, hgt⟩ := exists_measurable_superset_setLIntegral_eq hg.aemeasurable s
  refine ⟨t, hst, ht, le_antisymm ?_ (uintegral_mono_set hst)⟩
  grw [uintegral_le_lintegral hg hfg, hgt, ← heq]

/-- The sum of the lower Lebesgue integrals of two functions is less than or equal to the integral
of their sum. The other inequality needs one of these functions to be (a.e.-)measurable. -/
theorem le_lintegral_add (f g : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ ≤ ∫⁻ a, f a + g a ∂μ := by
  simp only [lintegral_def]
  refine ENNReal.biSup_add_biSup_le' (p := fun h : α →ₛ ℝ≥0∞ => h ≤ f)
    (q := fun h : α →ₛ ℝ≥0∞ => h ≤ g) ⟨0, zero_le⟩ ⟨0, zero_le⟩ fun f' hf' g' hg' => ?_
  exact le_iSup₂_of_le (f' + g') (add_le_add hf' hg') (add_lintegral _ _).ge

-- Use stronger lemmas `lintegral_add_left`/`lintegral_add_right` instead
theorem lintegral_add_aux {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ :=
  calc
    ∫⁻ a, f a + g a ∂μ =
        ∫⁻ a, (⨆ n, (eapprox f n : α → ℝ≥0∞) a) + ⨆ n, (eapprox g n : α → ℝ≥0∞) a ∂μ := by
      simp only [iSup_eapprox_apply, hf, hg]
    _ = ∫⁻ a, ⨆ n, (eapprox f n + eapprox g n : α → ℝ≥0∞) a ∂μ := by
      congr; funext a
      rw [ENNReal.iSup_add_iSup_of_monotone]
      · simp only [Pi.add_apply]
      · intro i j h
        exact monotone_eapprox _ h a
      · intro i j h
        exact monotone_eapprox _ h a
    _ = ⨆ n, (eapprox f n).lintegral μ + (eapprox g n).lintegral μ := by
      rw [lintegral_iSup]
      · congr
        funext n
        rw [← SimpleFunc.add_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
        simp only [Pi.add_apply, FunLike.coe_add]
      · fun_prop
      · intro i j h a
        dsimp
        gcongr <;> exact monotone_eapprox _ h _
    _ = (⨆ n, (eapprox f n).lintegral μ) + ⨆ n, (eapprox g n).lintegral μ := by
      refine (ENNReal.iSup_add_iSup_of_monotone ?_ ?_).symm <;>
        · intro i j h
          exact SimpleFunc.lintegral_mono (monotone_eapprox _ h) le_rfl
    _ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
      rw [lintegral_eq_iSup_eapprox_lintegral hf, lintegral_eq_iSup_eapprox_lintegral hg]

/-- If `f g : α → ℝ≥0∞` are two functions and one of them is (a.e.) measurable, then the Lebesgue
integral of `f + g` equals the sum of integrals. This lemma assumes that `f` is integrable, see also
`MeasureTheory.lintegral_add_right` and primed versions of these lemmas. -/
@[simp]
theorem lintegral_add_left {f : α → ℝ≥0∞} (hf : Measurable f) (g : α → ℝ≥0∞) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
  refine le_antisymm ?_ (le_lintegral_add _ _)
  rcases exists_measurable_le_lintegral_eq μ fun a => f a + g a with ⟨φ, hφm, hφ_le, hφ_eq⟩
  calc
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, φ a ∂μ := hφ_eq
    _ ≤ ∫⁻ a, f a + (φ a - f a) ∂μ := lintegral_mono fun a => le_add_tsub
    _ = ∫⁻ a, f a ∂μ + ∫⁻ a, φ a - f a ∂μ := lintegral_add_aux hf (hφm.sub hf)
    _ ≤ ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by gcongr with a; exact tsub_le_iff_left.2 <| hφ_le _

/-- The upper integral is subadditive without measurability assumptions. -/
theorem uintegral_add_le (f g : α → ℝ≥0∞) :
    ∫⁺ a, f a + g a ∂μ ≤ ∫⁺ a, f a ∂μ + ∫⁺ a, g a ∂μ := by
  obtain ⟨f', hf', hff', hf⟩ := exists_measurable_ge_uintegral_eq_lintegral μ f
  obtain ⟨g', hg', hgg', hg⟩ := exists_measurable_ge_uintegral_eq_lintegral μ g
  grw [uintegral_le_lintegral (hf'.fun_add hg') (fun a ↦ add_le_add (hff' a) (hgg' a)),
    lintegral_add_left hf', ← hf, ← hg]

/-- The upper integral is additive when the left summand is measurable. -/
@[simp, to_dual existing lintegral_add_left]
theorem uintegral_add_left {f : α → ℝ≥0∞} (hf : Measurable f) (g : α → ℝ≥0∞) :
    ∫⁺ a, f a + g a ∂μ = ∫⁺ a, f a ∂μ + ∫⁺ a, g a ∂μ := by
  refine le_antisymm (uintegral_add_le _ _) ?_
  obtain ⟨φ, hφm, hφ, hφeq⟩ := exists_measurable_ge_uintegral_eq_lintegral μ (fun a ↦ f a + g a)
  rw [hφeq]
  by_cases h : ∫⁻ a, φ a ∂μ = ∞
  · simp [h]
  have hgφ : g ≤ᵐ[μ] fun a ↦ φ a - f a := by
    filter_upwards [ae_lt_top hφm h] with a ha
    grw [← hφ a, ENNReal.add_sub_cancel_left]
    apply ne_top_of_le_ne_top ha.ne
    exact le_self_add.trans (hφ a)
  grw [uintegral_eq_lintegral hf, uintegral_le_lintegral_ae (hφm.fun_sub hf).aemeasurable hgφ,
    ← lintegral_add_left hf]
  exact lintegral_mono fun a ↦ (add_tsub_cancel_of_le (le_self_add.trans (hφ a))).le

@[to_dual uintegral_add_left']
theorem lintegral_add_left' {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (g : α → ℝ≥0∞) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
  rw [lintegral_congr_ae hf.ae_eq_mk, ← lintegral_add_left hf.measurable_mk,
    lintegral_congr_ae (hf.ae_eq_mk.fun_add (ae_eq_refl g))]

@[to_dual uintegral_add_right']
theorem lintegral_add_right' (f : α → ℝ≥0∞) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ := by
  simpa only [add_comm] using lintegral_add_left' hg f

/-- If `f g : α → ℝ≥0∞` are two functions and one of them is (a.e.) measurable, then the Lebesgue
integral of `f + g` equals the sum of integrals. This lemma assumes that `g` is integrable, see also
`MeasureTheory.lintegral_add_left` and primed versions of these lemmas. -/
@[to_dual (attr := simp) uintegral_add_right
  /-- The upper integral is additive when the right summand is measurable. -/]
theorem lintegral_add_right (f : α → ℝ≥0∞) {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, f a + g a ∂μ = ∫⁻ a, f a ∂μ + ∫⁻ a, g a ∂μ :=
  lintegral_add_right' f hg.aemeasurable

/-- The upper integral is subadditive over finite sums without measurability assumptions. -/
theorem uintegral_finsetSum_le (s : Finset β) (f : β → α → ℝ≥0∞) :
    ∫⁺ a, ∑ b ∈ s, f b a ∂μ ≤ ∑ b ∈ s, ∫⁺ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    simp only [Finset.sum_insert hbs]
    grw [uintegral_add_le, ih]

@[to_dual uintegral_finsetSum']
theorem lintegral_finsetSum' (s : Finset β) {f : β → α → ℝ≥0∞}
    (hf : ∀ b ∈ s, AEMeasurable (f b) μ) :
    ∫⁻ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [Finset.forall_mem_insert] at hf
    rw [lintegral_add_left' hf.1, ih hf.2]

@[to_dual uintegral_finsetSum]
theorem lintegral_finsetSum (s : Finset β) {f : β → α → ℝ≥0∞} (hf : ∀ b ∈ s, Measurable (f b)) :
    ∫⁻ a, ∑ b ∈ s, f b a ∂μ = ∑ b ∈ s, ∫⁻ a, f b a ∂μ :=
  lintegral_finsetSum' s fun b hb => (hf b hb).aemeasurable

/-- The upper integral is subadditive over countable sums without measurability assumptions. -/
theorem uintegral_tsum_le [Countable β] (f : β → α → ℝ≥0∞) :
    ∫⁺ a, ∑' i, f i a ∂μ ≤ ∑' i, ∫⁺ a, f i a ∂μ := by
  classical
  simp only [tsum_eq_iSup_sum]
  rw [uintegral_iSup_directed]
  · exact iSup_mono fun s ↦ uintegral_finsetSum_le s f
  · exact directed_of_isDirected_le fun s t hst a ↦ Finset.sum_le_sum_of_subset hst

@[to_dual uintegral_tsum]
theorem lintegral_tsum [Countable β] {f : β → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ a, ∑' i, f i a ∂μ = ∑' i, ∫⁻ a, f i a ∂μ := by
  classical
  simp only [tsum_eq_iSup_sum]
  rw [lintegral_iSup_directed]
  · simp [lintegral_finsetSum' _ fun i _ => hf i]
  · intro b
    exact Finset.aemeasurable_fun_sum _ fun i _ => hf i
  · intro s t
    use s ∪ t
    constructor
    · exact fun a => Finset.sum_le_sum_of_subset Finset.subset_union_left
    · exact fun a => Finset.sum_le_sum_of_subset Finset.subset_union_right

end Add

section Mul

@[simp]
theorem lintegral_const_mul (r : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, r * f a ∂μ = r * ∫⁻ a, f a ∂μ :=
  calc
    ∫⁻ a, r * f a ∂μ = ∫⁻ a, ⨆ n, (const α r * eapprox f n) a ∂μ := by
      congr
      funext a
      rw [← iSup_eapprox_apply hf, ENNReal.mul_iSup]
      simp
    _ = ⨆ n, r * (eapprox f n).lintegral μ := by
      rw [lintegral_iSup]
      · congr
        funext n
        rw [← SimpleFunc.const_mul_lintegral, ← SimpleFunc.lintegral_eq_lintegral]
      · intro n
        exact SimpleFunc.measurable _
      · intro i j h a
        simp only [mul_apply, coe_const, Function.const_apply]
        gcongr
        exact monotone_eapprox _ h _
    _ = r * ∫⁻ a, f a ∂μ := by rw [← ENNReal.mul_iSup, lintegral_eq_iSup_eapprox_lintegral hf]

theorem lintegral_const_mul'' (r : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ a, r * f a ∂μ = r * ∫⁻ a, f a ∂μ := by
  have A : ∫⁻ a, f a ∂μ = ∫⁻ a, hf.mk f a ∂μ := lintegral_congr_ae hf.ae_eq_mk
  have B : ∫⁻ a, r * f a ∂μ = ∫⁻ a, r * hf.mk f a ∂μ :=
    lintegral_congr_ae (EventuallyEq.fun_comp hf.ae_eq_mk _)
  rw [A, B, lintegral_const_mul _ hf.measurable_mk]

theorem lintegral_const_mul_le (r : ℝ≥0∞) (f : α → ℝ≥0∞) :
    r * ∫⁻ a, f a ∂μ ≤ ∫⁻ a, r * f a ∂μ := by
  rw [lintegral_def, ENNReal.mul_iSup]
  refine iSup_le fun s => ?_
  rw [ENNReal.mul_iSup, iSup_le_iff]
  intro hs
  rw [← SimpleFunc.const_mul_lintegral, lintegral_def]
  refine le_iSup_of_le (const α r * s) (le_iSup_of_le (fun x => ?_) le_rfl)
  simp only [mul_apply, coe_const, Function.const_apply]
  grw [hs x]

theorem lintegral_const_mul' (r : ℝ≥0∞) (f : α → ℝ≥0∞) (hr : r ≠ ∞) :
    ∫⁻ a, r * f a ∂μ = r * ∫⁻ a, f a ∂μ := by
  by_cases h : r = 0
  · simp [h]
  apply le_antisymm _ (lintegral_const_mul_le r f)
  have rinv : r * r⁻¹ = 1 := ENNReal.mul_inv_cancel h hr
  have rinv' : r⁻¹ * r = 1 := by
    rw [mul_comm]
    exact rinv
  have := lintegral_const_mul_le (μ := μ) r⁻¹ fun x => r * f x
  simp only [(mul_assoc _ _ _).symm, rinv'] at this
  simpa [(mul_assoc _ _ _).symm, rinv] using mul_le_mul_right this r

/-- Multiplication by any constant commutes with the upper integral, without measurability
assumptions. -/
@[simp]
theorem uintegral_const_mul (r : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁺ a, r * f a ∂μ = r * ∫⁺ a, f a ∂μ := by
  have hle (r : ℝ≥0∞) (f : α → ℝ≥0∞) :
      ∫⁺ a, r * f a ∂μ ≤ r * ∫⁺ a, f a ∂μ := by
    obtain ⟨g, hg, hfg, heq⟩ := exists_measurable_ge_uintegral_eq_lintegral μ f
    grw [uintegral_le_lintegral (measurable_const.fun_mul hg)
      (fun a ↦ mul_le_mul_right (hfg a) r), lintegral_const_mul r hg, ← heq]
  by_cases h0 : r = 0
  · simp [h0]
  by_cases hr : r = ∞
  · subst r
    calc
      ∫⁺ a, ∞ * f a ∂μ = ∫⁺ a, (Function.support f).indicator (fun _ ↦ ∞) a ∂μ := by
        apply uintegral_congr
        intro a
        by_cases h : f a = 0 <;> simp [h]
      _ = ∞ * μ (Function.support f) := uintegral_indicator_const _ _
      _ = ∞ * ∫⁺ a, f a ∂μ := by
        simp [ENNReal.top_mul', ← nonpos_iff_eq_zero, ← not_lt, uintegral_pos_iff_support]
  refine le_antisymm (hle r f) ?_
  grw [← ENNReal.mul_inv_cancel_left h0 hr (b := ∫⁺ a, r * f a ∂μ),
    ← hle r⁻¹ (fun a ↦ r * f a)]
  simp [ENNReal.inv_mul_cancel_left h0 hr]

theorem lintegral_mul_const (r : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a * r ∂μ = (∫⁻ a, f a ∂μ) * r := by simp_rw [mul_comm, lintegral_const_mul r hf]

theorem lintegral_mul_const'' (r : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ a, f a * r ∂μ = (∫⁻ a, f a ∂μ) * r := by simp_rw [mul_comm, lintegral_const_mul'' r hf]

theorem lintegral_mul_const_le (r : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∫⁻ a, f a ∂μ) * r ≤ ∫⁻ a, f a * r ∂μ := by
  simp_rw [mul_comm, lintegral_const_mul_le r f]

theorem lintegral_mul_const' (r : ℝ≥0∞) (f : α → ℝ≥0∞) (hr : r ≠ ∞) :
    ∫⁻ a, f a * r ∂μ = (∫⁻ a, f a ∂μ) * r := by simp_rw [mul_comm, lintegral_const_mul' r f hr]

theorem uintegral_mul_const (r : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∫⁺ a, f a * r ∂μ = (∫⁺ a, f a ∂μ) * r := by
  simp_rw [mul_comm, uintegral_const_mul]

/-- A double integral of a product where each factor contains only one variable
is a product of integrals -/
theorem lintegral_lintegral_mul {β} [MeasurableSpace β] {ν : Measure β} {f : α → ℝ≥0∞}
    {g : β → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    ∫⁻ x, ∫⁻ y, f x * g y ∂ν ∂μ = (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν := by
  simp [lintegral_const_mul'' _ hg, lintegral_mul_const'' _ hf]

theorem lintegral_lintegral_mul_le {β} [MeasurableSpace β] {ν : Measure β} (f : α → ℝ≥0∞)
    (g : β → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν ≤ ∫⁻ x, ∫⁻ y, f x * g y ∂ν ∂μ := by
  grw [lintegral_mul_const_le]
  refine lintegral_mono fun a ↦ ?_
  grw [lintegral_const_mul_le]

/-- An iterated upper integral of a product with separate variables is a product of upper
integrals, without measurability assumptions. -/
theorem uintegral_uintegral_mul {β} [MeasurableSpace β] {ν : Measure β}
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    ∫⁺ x, ∫⁺ y, f x * g y ∂ν ∂μ = (∫⁺ x, f x ∂μ) * ∫⁺ y, g y ∂ν := by
  simp [uintegral_mul_const]

end Mul

section Trim

variable {m m0 : MeasurableSpace α}

-- Keep the order on measurable spaces fixed when translating these proofs.
@[to_dual (dont_translate := α) uintegral_trim]
theorem lintegral_trim {μ : Measure α} (hm : m ≤ m0) {f : α → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ a, f a ∂μ.trim hm = ∫⁻ a, f a ∂μ := by
  refine
    @Measurable.ennreal_induction α m (fun f => ∫⁻ a, f a ∂μ.trim hm = ∫⁻ a, f a ∂μ) ?_ ?_ ?_ f hf
  · intro c s hs
    rw [lintegral_indicator hs, lintegral_indicator (hm s hs), setLIntegral_const,
      setLIntegral_const]
    suffices h_trim_s : μ.trim hm s = μ s by rw [h_trim_s]
    exact trim_measurableSet_eq hm hs
  · intro f g _ hf _ hf_prop hg_prop
    have h_m := lintegral_add_left (μ := Measure.trim μ hm) hf g
    have h_m0 := lintegral_add_left (μ := μ) (Measurable.mono hf hm le_rfl) g
    rwa [hf_prop, hg_prop, ← h_m0] at h_m
  · intro f hf hf_mono hf_prop
    rw [lintegral_iSup hf hf_mono]
    rw [lintegral_iSup (fun n => Measurable.mono (hf n) hm le_rfl) hf_mono]
    congr with n
    exact hf_prop n

@[to_dual (dont_translate := α) uintegral_trim_ae]
theorem lintegral_trim_ae {μ : Measure α} (hm : m ≤ m0) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.trim hm)) : ∫⁻ a, f a ∂μ.trim hm = ∫⁻ a, f a ∂μ := by
  rw [lintegral_congr_ae (ae_eq_of_ae_eq_trim hf.ae_eq_mk), lintegral_congr_ae hf.ae_eq_mk,
    lintegral_trim hm hf.measurable_mk]

theorem setLIntegral_trim_ae {μ : Measure α} (hm : m ≤ m0) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.trim hm)) {s : Set α} (hs : MeasurableSet[m] s) :
    ∫⁻ x in s, f x ∂μ.trim hm = ∫⁻ x in s, f x ∂μ := by
  rw [← lintegral_trim_ae hm]
  all_goals rw [← restrict_trim hm _ hs]
  exact hf.restrict

-- The upper theorem only requires measurability on the set of integration.
theorem setUIntegral_trim_ae {μ : Measure α} (hm : m ≤ m0) {f : α → ℝ≥0∞}
    {s : Set α} (hf : AEMeasurable f ((μ.trim hm).restrict s)) (hs : MeasurableSet[m] s) :
    ∫⁺ x in s, f x ∂μ.trim hm = ∫⁺ x in s, f x ∂μ := by
  rw [restrict_trim hm μ hs] at hf ⊢
  exact uintegral_trim_ae hm hf

@[to_dual (dont_translate := α) setUIntegral_trim]
theorem setLIntegral_trim {μ : Measure α} (hm : m ≤ m0) {f : α → ℝ≥0∞}
    (hf : Measurable[m] f) {s : Set α} (hs : MeasurableSet[m] s) :
    ∫⁻ x in s, f x ∂μ.trim hm = ∫⁻ x in s, f x ∂μ := by
  rw [restrict_trim hm μ hs, lintegral_trim hm hf]

end Trim

end MeasureTheory
