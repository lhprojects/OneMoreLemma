import OML.Zlobin2.IharaStructural

namespace Zlobin2

/-- The specific weight-eleven linear combination of Ihara brackets is
primitive for the coproduct with all three shuffle letters primitive. -/
theorem weightEleven_primitive_shuffle :
    PrimitiveCoproduct (none : Option (Letter → Letter → Letter)) weightElevenCoefficient := by
  apply (primitiveCoproduct_iff _ _).mpr
  exact ⟨rfl, weightEleven_shuffle_vanishes_structural⟩

/-- The same polynomial has primitive harmonic projection for the signed
merge. The depth-one check makes the correction term vanish. -/
theorem weightEleven_primitive_harmonic :
    PrimitiveCoproduct (some mergeBlock) (weightElevenCoefficient ∘ encode) := by
  apply (primitiveCoproduct_iff _ _).mpr
  refine ⟨rfl, ?_⟩
  intro u v hu hv
  simpa only [dualCoproduct, List.map_map] using weightEleven_stuffle_vanishes_structural u v hu hv

end Zlobin2
