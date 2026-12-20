module

public import StrongCarleson.HyperbolicDist

/-!
# The Schwarz–Pick lemma

Fact (F5) of the manuscript, proved at the end of the proof of Lemma 2.1 (ii): an analytic
self-map `f` of the unit disk does not increase the hyperbolic distance,
`β(f(p), f(q)) ≤ β(p,q)`. The proof applies the Schwarz lemma to
`φ_{-f(p)} ∘ f ∘ φ_p`, which fixes zero, at the point `φ_{-p}(q)`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Metric

namespace StrongCarleson

/-- `φ_a` is complex differentiable on the open unit disk. -/
theorem differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro v hv
  have hv' : ‖v‖ < 1 := by simpa using hv
  have hne := one_add_conj_mul_ne_zero ha hv'.le
  have h : DifferentiableAt ℂ (fun v : ℂ => (v + a) / (1 + conj a * v)) v :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) hne
  exact h.differentiableWithinAt

/-- `φ_a` maps the open unit disk into itself. -/
theorem mapsTo_mob {a : ℂ} (ha : ‖a‖ < 1) : Set.MapsTo (mob a) (ball 0 1) (ball 0 1) := by
  intro v hv
  have hv' : ‖v‖ < 1 := by simpa using hv
  simpa using norm_mob_lt_one ha hv'

/-- Schwarz–Pick lemma (F5) for the pseudo-hyperbolic distance. -/
theorem pdist_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (f p) (f q) ≤ pdist p q := by
  have hfp : ‖f p‖ < 1 := by
    simpa using hm (show p ∈ ball (0 : ℂ) 1 by simpa using hp)
  have hnfp : ‖-f p‖ < 1 := by rwa [norm_neg]
  have hnp : ‖-p‖ < 1 := by rwa [norm_neg]
  have hgd : DifferentiableOn ℂ (fun z => mob (-f p) (f (mob p z))) (ball 0 1) :=
    (differentiableOn_mob hnfp).comp (hd.comp (differentiableOn_mob hp) (mapsTo_mob hp))
      (fun z hz => hm (mapsTo_mob hp hz))
  have hgm : Set.MapsTo (fun z => mob (-f p) (f (mob p z))) (ball 0 1) (closedBall 0 1) :=
    fun z hz => ball_subset_closedBall (mapsTo_mob hnfp (hm (mapsTo_mob hp hz)))
  have hg0 : (fun z => mob (-f p) (f (mob p z))) 0 = 0 := by
    simp only [mob_zero_right, mob_neg_left_self]
  have key := Complex.norm_le_norm_of_mapsTo_ball hgd hgm hg0 (norm_mob_lt_one hnp hq)
  simp only [mob_mob_neg hp hq] at key
  rw [pdist_eq_norm_mob, pdist_eq_norm_mob]
  exact key

/-- Schwarz–Pick lemma (F5): an analytic self-map of the disk does not increase the hyperbolic
distance. -/
theorem hdist_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (f p) (f q) ≤ hdist p q :=
  Real.artanh_le_artanh (by linarith [pdist_nonneg (f p) (f q)]) (pdist_lt_one hp hq)
    (pdist_map_le hd hm hp hq)

/-- Schwarz–Pick lemma (F5) for `d(·,·)`. -/
theorem dd_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (f p) (f q) ≤ dd p q := by
  have hfp : ‖f p‖ < 1 := by
    simpa using hm (show p ∈ ball (0 : ℂ) 1 by simpa using hp)
  have hfq : ‖f q‖ < 1 := by
    simpa using hm (show q ∈ ball (0 : ℂ) 1 by simpa using hq)
  exact dd_le_dd_of_pdist_le hfp hfq hp hq (pdist_map_le hd hm hp hq)

end StrongCarleson
