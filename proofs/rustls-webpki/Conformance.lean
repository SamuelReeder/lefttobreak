import Conformance.Constraints
import Conformance.DER

#print axioms WebPKI.Constraints.excludedDominates
#print axioms WebPKI.Constraints.permittedRequiresMatch

#print axioms WebPKI.IP.byteMasked
#print axioms WebPKI.IP.ipv4Masked
#print axioms WebPKI.IP.ipv6Masked
#print axioms WebPKI.IP.maskBytePrefixes
#print axioms WebPKI.IP.afterZero
#print axioms WebPKI.IP.matched_iff
#print axioms WebPKI.IP.scanCanonical
#print axioms WebPKI.IP.checkMatched
#print axioms WebPKI.IP.invalidAtCursor
#print axioms WebPKI.IP.mismatchStops
#print axioms WebPKI.IP.badAddressLength
#print axioms WebPKI.IP.badConstraintLength
#print axioms WebPKI.IP.familyMismatch
#print axioms WebPKI.IP.hostBitsIgnored

#print axioms WebPKI.DNS.foldEquivalence
#print axioms WebPKI.DNS.literalComparison
#print axioms WebPKI.DNS.asciiCase
#print axioms WebPKI.DNS.equalLengthLiteral
#print axioms WebPKI.DNS.labelBoundary
#print axioms WebPKI.DNS.dottedSuffix
#print axioms WebPKI.DNS.examples

#print axioms WebPKI.DER.decode_encode
#print axioms WebPKI.DER.encode_decode
#print axioms WebPKI.DER.nonminimalRejected
#print axioms WebPKI.DER.highTagRejected
#print axioms WebPKI.DER.limitRejected
#print axioms WebPKI.DER.tlvRoundtrip
#print axioms WebPKI.DER.tlvCanonical
