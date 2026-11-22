import SmollReemanian.StrongTheorems

/-!
External compiler log audit for the stable strong-theorem cutout entrypoints.
The main verifier compiles every project module from source and retains this
module's output log.  A dedicated parsed audit can later promote the bundle;
this file does not itself alter any theorem or assumption.
-/

#print axioms SmollReemanian.StrongTheorems.nativeRH_of_semanticStrongPNT
#print axioms SmollReemanian.StrongTheorems.nativeRH_of_telescopingStrongPNT
#print axioms SmollReemanian.StrongTheorems.directSpectralRow
#print axioms SmollReemanian.StrongTheorems.primeArchimedeanDerivative
#print axioms SmollReemanian.StrongTheorems.shiftedTaylorRemainder
#print axioms SmollReemanian.StrongTheorems.rationalMassPacketVariation
#print axioms SmollReemanian.StrongTheorems.cofinalActualVariation_of_discretePackets
#print axioms SmollReemanian.StrongTheorems.nativeRH_of_threeStageCertificate
#print axioms SmollReemanian.StrongTheorems.nativeRH_of_actualPositiveRealization
#print axioms SmollReemanian.StrongTheorems.nativeRH_of_actualFluxInterface
