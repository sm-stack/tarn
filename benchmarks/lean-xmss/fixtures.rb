# Generate the Adder cases and a sequential stream for Forge from the same pin.
require 'json'
require 'yaml'

def binary(hex)
  raise 'invalid hex' unless /\A0x(?:\h\h)*\z/.match?(hex)
  [hex[2..-1]].pack('H*')
end

dir = '.upstream/vectors'
cases = JSON.parse(File.read("#{dir}/cases.json")).fetch('cases')
paths = cases.map { |c| c.fetch('path') }
raise 'incomplete manifest' unless paths.sort == Dir.chdir(dir) { Dir['**/data.yaml'].map { |f| File.dirname(f) }.sort }
raise 'unexpected corpus' unless cases.size == 733 && cases.count { |c| c['suite'] == 'leanvm' } == 12
# Keep the benchmark and gas log indices tied to the intended fixtures.
raise 'unexpected leanVM case' unless paths.first == 'leanvm/xmss/verify/verify_valid'
raise 'unexpected leaf cases' unless paths[134, 2] == %w[verify/valid/leaf_00000000 verify/valid/leaf_ffffffff]

manifest = File.read('Adder.toml.in')
File.open('.upstream/vectors.bin', 'wb') do |out|
  # u16 big-endian length, one-byte result, then raw key || message || signature.
  # Each PoP also carries the registration result and BLS key for recomputing M.
  add = lambda do |id, name, data, expected|
    File.binwrite(".upstream/inputs/#{id}.bin", data)
    manifest << <<~TOML

      [[test]]
      name = #{name.to_json}
      calldata_file = ".upstream/inputs/#{id}.bin"
      #{expected ? 'returns = [1]' : 'revert = ""'}
    TOML
    out << [data.bytesize, expected ? 1 : 0].pack('nC') << data
  end

  cases.each_with_index do |c, i|
    path = paths[i]
    vector = YAML.safe_load(File.read("#{dir}/#{path}/data.yaml"))
    fields = %w[public_key message signature].map { |k| binary(vector.fetch('input').fetch(k)) }
    expected = c.fetch('output')
    raise path unless vector.fetch('output') == expected
    raise path unless (fields.map(&:bytesize) == [36, 36, 1894]) == !expected.nil?
    add.call(i, path, fields.join, expected)
  end

  pop = JSON.parse(File.read("#{dir}/leanxmss_pop.json"))
  raise 'wrong chain' unless Integer(pop.fetch('chainId')) == 31337
  entries = %w[proofs wrongMessage notCodeword wrongRoot otherChain].flat_map { |k| pop.fetch(k) }
  entries << pop.fetch('zeroLastSibling')
  raise 'unexpected PoP corpus' unless entries.size == 29
  entries.each_with_index do |e, i|
    key, msg, sig, bls = %w[xmssPubkey message signature blsPubkey].map { |k| binary(e.fetch(k)) }
    raise 'bad PoP size' unless [key, msg, sig, bls].map(&:bytesize) == [36, 36, 1894, 48]
    add.call(cases.size + i, "pop/#{i}", key + msg + sig, e.fetch('verifies'))
    out << [e.fetch('registers') ? 1 : 0].pack('C') << bls
  end
end
File.write('Adder.toml', manifest)
